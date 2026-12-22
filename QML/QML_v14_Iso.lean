import QML.QML_v14_Model
import QML.QML_v14_Proof

/-!
# QML v14 — invariance under isomorphism

Models isomorphic world by world agree on every formula (`docs/v12-metatheory-todo.md` §9
item 12).  An isomorphism (`Model.Iso`) is a bijection of worlds keeping accessibility, and at
each world bijections of the base objects, the necessary objects and the possible objects of each
body, commuting with the relations and functions and with the model's own links between worlds:
a necessary object's values (`ev`), a possible object's extent and contents (`ext`, `cont`).
Nothing else is asked: no carrier of one world is compared with another's, since satisfaction
never does so either.

* `SemTy.map`: semantic types along a map of worlds; `FrameIso.dom`: the induced bijection of
  every carrier `Dom w S`; `FrameIso.obj`: of objects.
* ⭐`Env.get_map`, `Term.interp_map`: addresses and terms keep their values along the map.
* ⭐⭐`sat_map`: truth is kept, `sat (η.map I) φ ↔ sat η φ`.
* ⭐⭐`Model.Iso.valid_iff`, `Model.Iso.full_iff`: validity on a tree and Henkin's condition.

Classical reasoning is used freely here: this is the semantics.
-/

namespace V14

universe u v

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-! ## Semantic types along a map of worlds -/

namespace SemTy

omit [ModalSys]

/-- ⭐**A semantic type along a map of worlds.** -/
def map {W : Type u} {W' : Type v} (f : W → W') : SemTy W → SemTy W'
  | .base => .base
  | .unit => .unit
  | .prod S T => .prod (map f S) (map f T)
  | .nu B => .nu (map f B)
  | .at w S => .at (f w) (map f S)
  | .atB i S => .atB i (map f S)
  | .dia A => .dia (map f A)

variable {W : Type u} {W' : Type v}

theorem map_id : ∀ S : SemTy W, S.map id = S
  | .base => rfl
  | .unit => rfl
  | .prod S T => by rw [map, map_id S, map_id T]
  | .nu B => by rw [map, map_id B]
  | .at w S => by rw [map, map_id S]; rfl
  | .atB i S => by rw [map, map_id S]
  | .dia A => by rw [map, map_id A]

theorem map_map {W'' : Type*} (f : W → W') (g : W' → W'') :
    ∀ S : SemTy W, (S.map f).map g = S.map (g ∘ f)
  | .base => rfl
  | .unit => rfl
  | .prod S T => by rw [map, map, map, map_map f g S, map_map f g T]
  | .nu B => by rw [map, map, map, map_map f g B]
  | .at w S => by rw [map, map, map, map_map f g S]; rfl
  | .atB i S => by rw [map, map, map, map_map f g S]
  | .dia A => by rw [map, map, map, map_map f g A]

theorem map_equiv_symm (e : W ≃ W') (S : SemTy W) : (S.map e).map e.symm = S := by
  rw [map_map]
  conv_rhs => rw [← map_id S]
  congr 1
  funext x
  exact e.symm_apply_apply x

theorem map_injective (e : W ≃ W') : Function.Injective (map e) := fun S T h => by
  rw [← map_equiv_symm e S, ← map_equiv_symm e T, h]

theorem map_surjective (e : W ≃ W') : Function.Surjective (map e) := fun S =>
  ⟨S.map e.symm, by simpa using map_equiv_symm e.symm S⟩

/-- ⭐**Opening commutes with the map.** -/
theorem map_inst (f : W → W') : ∀ (k : ℕ) (w : W) (S : SemTy W),
    (S.inst k w).map f = (S.map f).inst k (f w)
  | _, _, .base => rfl
  | _, _, .unit => rfl
  | k, w, .prod S T => by simp only [inst, map, map_inst f k w S, map_inst f k w T]
  | k, w, .nu B => by simp only [inst, map, map_inst f (k + 1) w B]
  | k, w, .at u S => by simp only [inst, map, map_inst f k w S]
  | k, w, .atB i S => by
      simp only [inst, map, atInst]
      split_ifs <;> simp only [map, map_inst f k w S]
  | k, w, .dia A => by simp only [inst, map, map_inst f (k + 1) w A]

theorem map_atRef (f : W → W') (ws : WRef → W) (k : ℕ) (r : WRef) (S : SemTy W) :
    (atRef ws k r S).map f = atRef (f ∘ ws) k r (S.map f) := by
  cases r with
  | free p => rfl
  | bnd i => simp only [atRef]; split_ifs <;> rfl

/-- ⭐**Meaning commutes with the map.** -/
theorem map_ofTyK (f : W → W') (ws : WRef → W) :
    ∀ (k : ℕ) (A : Ty), (ofTyK ws k A).map f = ofTyK (f ∘ ws) k A
  | _, .base => rfl
  | _, .unit => rfl
  | k, .prod A B => by simp only [ofTyK, map, map_ofTyK f ws k A, map_ofTyK f ws k B]
  | k, .nu B => by simp only [ofTyK, map, map_ofTyK f ws (k + 1) B]
  | k, .at r A => by simp only [ofTyK, map_atRef, map_ofTyK f ws k A]
  | k, .dia A => by simp only [ofTyK, map, map_ofTyK f ws (k + 1) A]

theorem map_ofTy (f : W → W') (ws : WRef → W) :
    ∀ A : Ty, (ofTy ws A).map f = ofTy (f ∘ ws) A
  | .base => rfl
  | .unit => rfl
  | .prod A B => by simp only [ofTy, map, map_ofTy f ws A, map_ofTy f ws B]
  | .nu B => by simp only [ofTy, map, map_ofTyK]
  | .at r A => by simp only [ofTy, map, map_ofTy f ws A]; rfl
  | .dia A => by simp only [ofTy, map, map_ofTyK]

end SemTy

/-! ## Isomorphisms of frames -/

/-- ⭐**An isomorphism of frames**: a bijection of worlds keeping accessibility, and at each world
    bijections of the base objects and of the necessary and possible objects of each body. -/
structure FrameIso (F : Frame.{u} σ) (F' : Frame.{v} σ) where
  w : F.W ≃ F'.W
  rel : ∀ a b, F.R a b ↔ F'.R (w a) (w b)
  d : ∀ x, F.D x ≃ F'.D (w x)
  nec : ∀ x G, F.Nec x G ≃ F'.Nec (w x) (G.map w)
  pos : ∀ x G, F.Pos x G ≃ F'.Pos (w x) (G.map w)

namespace FrameIso

variable {F : Frame.{u} σ} {F' : Frame.{v} σ} (I : FrameIso F F')

/-- ⭐**The induced bijection of every carrier.** -/
def dom : (x : F.W) → (S : SemTy F.W) → F.Dom x S ≃ F'.Dom (I.w x) (S.map I.w)
  | x, .base => I.d x
  | _, .unit => Equiv.punitEquivPUnit
  | x, .prod S T => Equiv.prodCongr (dom x S) (dom x T)
  | x, .nu B => I.nec x B
  | _, .at v S => dom v S
  | x, .atB _ S => dom x S
  | x, .dia A => I.pos x A

/-- ⭐**Objects along the isomorphism.** -/
def obj (o : F.Obj) : F'.Obj := ⟨I.w o.1, o.2.1.map I.w, I.dom o.1 o.2.1 o.2.2⟩

theorem obj_injective : Function.Injective I.obj := by
  rintro ⟨x, S, a⟩ ⟨y, T, b⟩ h
  simp only [obj, Sigma.mk.inj_iff] at h
  obtain ⟨hw, h⟩ := h
  obtain rfl := I.w.injective hw
  have hS := ((Sigma.mk.inj_iff).mp (eq_of_heq h)).1
  obtain rfl := SemTy.map_injective I.w hS
  have ha := eq_of_heq ((Sigma.mk.inj_iff).mp (eq_of_heq h)).2
  obtain rfl := (I.dom x S).injective ha
  rfl

theorem obj_surjective : Function.Surjective I.obj := by
  rintro ⟨x', S', a'⟩
  obtain ⟨x, rfl⟩ := I.w.surjective x'
  obtain ⟨S, rfl⟩ := SemTy.map_surjective I.w S'
  obtain ⟨a, rfl⟩ := (I.dom x S).surjective a'
  exact ⟨⟨x, S, a⟩, rfl⟩

/-- ⭐**Quantifying over a carrier**, across the isomorphism. -/
theorem forall_dom {x : F.W} {S : SemTy F.W} {S' : SemTy F'.W} (e : S' = S.map I.w)
    (Q : F'.Obj → Prop) :
    (∀ a' : F'.Dom (I.w x) S', Q ⟨I.w x, S', a'⟩) ↔ ∀ a : F.Dom x S, Q (I.obj ⟨x, S, a⟩) := by
  subst e
  refine ⟨fun h a => h _, fun h a' => ?_⟩
  have := h ((I.dom x S).symm a')
  simp only [obj, Equiv.apply_symm_apply] at this
  exact this

theorem exists_dom {x : F.W} {S : SemTy F.W} {S' : SemTy F'.W} (e : S' = S.map I.w)
    (Q : F'.Obj → Prop) :
    (∃ a' : F'.Dom (I.w x) S', Q ⟨I.w x, S', a'⟩) ↔ ∃ a : F.Dom x S, Q (I.obj ⟨x, S, a⟩) := by
  subst e
  refine ⟨fun ⟨a', h⟩ => ⟨(I.dom x S).symm a', ?_⟩, fun ⟨a, h⟩ => ⟨_, h⟩⟩
  simp only [obj, Equiv.apply_symm_apply]
  exact h

/-- Reading an object as one of a world and type, across the isomorphism. -/
theorem as_map (x : F.W) (S : SemTy F.W) (o : F.Obj) :
    (Frame.Obj.as x S o).map (I.dom x S) = Frame.Obj.as (I.w x) (S.map I.w) (I.obj o) := by
  obtain ⟨y, T, a⟩ := o
  by_cases h : y = x ∧ T = S
  · obtain ⟨rfl, rfl⟩ := h
    rw [Frame.Obj.as_self]
    exact (Frame.Obj.as_self _).symm
  · have h' : ¬ (I.w y = I.w x ∧ T.map I.w = S.map I.w) := fun ⟨e₁, e₂⟩ =>
      h ⟨I.w.injective e₁, SemTy.map_injective I.w e₂⟩
    simp only [Frame.Obj.as, obj, dif_neg h, dif_neg h', Option.map_none]

/-- Pairs, across the isomorphism. -/
theorem pair_map (o₁ o₂ : F.Obj) : (o₁.pair o₂).map I.obj = (I.obj o₁).pair (I.obj o₂) := by
  obtain ⟨x, S, a⟩ := o₁
  obtain ⟨y, T, b⟩ := o₂
  simp only [Frame.Obj.pair]
  change _ = (Frame.Obj.as (I.w x) (T.map I.w) (I.obj ⟨y, T, b⟩)).map _
  rw [← as_map, Option.map_map, Option.map_map]
  rfl

end FrameIso

/-! ## Isomorphisms of models -/

/-- ⭐⭐**An isomorphism of models**: of their frames, commuting with the relations and functions
    and with the model's links between worlds: a necessary object's values, a possible object's
    extent and contents. -/
structure Model.Iso (M : Model.{u} σ) (M' : Model.{v} σ) where
  fr : FrameIso M.frame M'.frame
  relI : ∀ r x (args : Fin (σ.relArity r) → M.frame.D x),
    M.relInterp r x args ↔ M'.relInterp r (fr.w x) (fun i => fr.d x (args i))
  funcI : ∀ f x (args : Fin (σ.funcArity f) → M.frame.D x),
    fr.d x (M.funcInterp f x args) = M'.funcInterp f (fr.w x) (fun i => fr.d x (args i))
  ev : ∀ {x : M.frame.W} {G : SemTy M.frame.W} (n : M.frame.Nec x G) (y : M.frame.W)
    (h : M.frame.R x y), fr.obj ⟨x, G.inst 0 y, M.ev n y h⟩ =
      ⟨fr.w x, (G.map fr.w).inst 0 (fr.w y), M'.ev (fr.nec x G n) (fr.w y) ((fr.rel x y).mp h)⟩
  ext : ∀ {x : M.frame.W} {G : SemTy M.frame.W} (p : M.frame.Pos x G) (y : M.frame.W),
    M.ext p y ↔ M'.ext (fr.pos x G p) (fr.w y)
  cont : ∀ {x : M.frame.W} {G : SemTy M.frame.W} (p : M.frame.Pos x G) (y : M.frame.W)
    (h : M.ext p y), fr.obj ⟨y, G.inst 0 y, M.cont p y h⟩ =
      ⟨fr.w y, (G.map fr.w).inst 0 (fr.w y), M'.cont (fr.pos x G p) (fr.w y) ((ext p y).mp h)⟩

variable {M : Model.{u} σ} {M' : Model.{v} σ} (I : M.Iso M')

/-- ⭐**An environment along the isomorphism.** -/
def Env.map (η : Env M) : Env M' where
  world p := I.fr.w (η.world p)
  root r := (η.root r).map I.fr.obj

namespace Env

variable (η : Env M)

theorem push_map (p : Pos) (y : M.frame.W) :
    (η.push p y).map I = (η.map I).push p (I.fr.w y) := by
  simp only [Env.map, Env.push, Env.mk.injEq]
  constructor <;> funext q <;> split_ifs <;> rfl

theorem set_map (r : Root) (o : M.frame.Obj) :
    (η.set r o).map I = (η.map I).set r (I.fr.obj o) := by
  simp only [Env.map, Env.set, Env.mk.injEq, true_and]
  funext r'
  split_ifs <;> rfl

theorem wsem_map (ρ : ℕ → M.frame.W) :
    (η.map I).wsem (fun i => I.fr.w (ρ i)) = I.fr.w ∘ η.wsem ρ := by
  funext r
  cases r <;> rfl

theorem semTy_map (ρ : ℕ → M.frame.W) (A : Ty) :
    (η.map I).semTy (fun i => I.fr.w (ρ i)) A = (η.semTy ρ A).map I.fr.w := by
  rw [semTy, semTy, SemTy.map_ofTy, wsem_map]

theorem sem_map (T : Ty) : (η.map I).sem T = (η.sem T).map I.fr.w :=
  semTy_map I η η.ρ₀ T

theorem semB_map (B : Ty) : (η.map I).semB (η.map I).ρ₀ B = (η.semB η.ρ₀ B).map I.fr.w := by
  rw [semB, semB, SemTy.map_ofTyK]
  exact congrArg (fun ws => SemTy.ofTyK ws 1 B) (wsem_map I η η.ρ₀)

end Env

/-- ⭐**A step keeps its value along the isomorphism.** -/
theorem Model.Iso.stepObj_map (ws : Pos → M.frame.W) (o : M.frame.Obj) (s : Step) :
    M'.stepObj (fun p => I.fr.w (ws p)) (I.fr.obj o) s = (M.stepObj ws o s).map I.fr.obj := by
  obtain ⟨x, S, a⟩ := o
  cases s with
  | fst => cases S <;> rfl
  | snd => cases S <;> rfl
  | «at» _ => cases S <;> rfl
  | app u =>
      cases S with
      | nu G =>
          change M'.appObj ⟨I.fr.w x, .nu (G.map I.fr.w), I.fr.nec x G a⟩ (I.fr.w (ws u)) =
            (M.appObj ⟨x, .nu G, a⟩ (ws u)).map I.fr.obj
          simp only [Model.appObj]
          by_cases h : M.frame.R x (ws u)
          · rw [dif_pos h, dif_pos ((I.fr.rel _ _).mp h), Option.map_some]
            exact congrArg some (I.ev a (ws u) h).symm
          · rw [dif_neg h, dif_neg (fun h' => h ((I.fr.rel _ _).mpr h')), Option.map_none]
      | _ => rfl
  | dia u =>
      cases S with
      | dia G =>
          change M'.diaObj ⟨I.fr.w x, .dia (G.map I.fr.w), I.fr.pos x G a⟩ (I.fr.w (ws u)) =
            (M.diaObj ⟨x, .dia G, a⟩ (ws u)).map I.fr.obj
          simp only [Model.diaObj]
          by_cases h : M.ext a (ws u)
          · rw [dif_pos h, dif_pos ((I.ext a _).mp h), Option.map_some]
            exact congrArg some (I.cont a (ws u) h).symm
          · rw [dif_neg h, dif_neg (fun h' => h ((I.ext a _).mpr h')), Option.map_none]
      | _ => rfl

/-- ⭐**An address keeps its value along the isomorphism.** -/
theorem Env.get_map (η : Env M) : ∀ a : Addr, (η.map I).get a = (η.get a).map I.fr.obj
  | .root _ => rfl
  | .step a s => by
      rw [get, get, Env.get_map η a]
      cases η.get a with
      | none => rfl
      | some o => exact I.stepObj_map η.world o s

/-! ## Values from their parts -/

theorem Frame.Obj.mk_inj {F : Frame.{u} σ} {x : F.W} {S : SemTy F.W} {a b : F.Dom x S}
    (h : (⟨x, S, a⟩ : F.Obj) = ⟨x, S, b⟩) : a = b := by
  simpa using h

/-- The `ν`-object with the given values is the one. -/
theorem Model.nuVal_spec (N : Model.{u} σ) {x : N.frame.W} {G : SemTy N.frame.W}
    {J : N.frame.W → Option N.frame.Obj} {n : N.frame.Nec x G}
    (hn : ∀ y hy, J y = some ⟨x, G.inst 0 y, N.ev n y hy⟩) :
    N.nuVal x G J = some ⟨x, .nu G, n⟩ := by
  have h : ∃ n : N.frame.Nec x G, ∀ y hy, J y = some ⟨x, G.inst 0 y, N.ev n y hy⟩ := ⟨n, hn⟩
  rw [Model.nuVal, dif_pos h]
  have e : h.choose = n := N.ev_inj fun y hy =>
    Frame.Obj.mk_inj (Option.some.inj ((h.choose_spec y hy).symm.trans (hn y hy)))
  rw [e]

/-- The possible object with the given extent and contents is the one. -/
theorem Model.diaVal_spec (N : Model.{u} σ) {x : N.frame.W} {G : SemTy N.frame.W}
    {E : N.frame.W → Prop} {J : N.frame.W → Option N.frame.Obj} {q : N.frame.Pos x G}
    (he : ∀ y, N.ext q y ↔ N.frame.R x y ∧ E y)
    (hq : ∀ y hy, J y = some ⟨y, G.inst 0 y, N.cont q y hy⟩) :
    N.diaVal x G E J = some ⟨x, .dia G, q⟩ := by
  have h : ∃ q : N.frame.Pos x G, (∀ y, N.ext q y ↔ N.frame.R x y ∧ E y) ∧
      ∀ y hy, J y = some ⟨y, G.inst 0 y, N.cont q y hy⟩ := ⟨q, he, hq⟩
  rw [Model.diaVal, dif_pos h]
  have e : h.choose = q := N.pos_inj (fun y => (h.choose_spec.1 y).trans (he y).symm)
    fun y h₁ h₂ => Frame.Obj.mk_inj (Option.some.inj
      ((h.choose_spec.2 y h₁).symm.trans (hq y h₂)))
  rw [e]

namespace Model.Iso

/-- ⭐**A `ν`-object from its values**, along the isomorphism. -/
theorem nuVal_map {x : M.frame.W} {G : SemTy M.frame.W} {J : M.frame.W → Option M.frame.Obj}
    {J' : M'.frame.W → Option M'.frame.Obj} (hJ : ∀ y, J' (I.fr.w y) = (J y).map I.fr.obj) :
    M'.nuVal (I.fr.w x) (G.map I.fr.w) J' = (M.nuVal x G J).map I.fr.obj := by
  by_cases h : ∃ n : M.frame.Nec x G, ∀ y hy, J y = some ⟨x, G.inst 0 y, M.ev n y hy⟩
  · obtain ⟨n, hn⟩ := h
    rw [M.nuVal_spec hn, Option.map_some]
    refine M'.nuVal_spec (n := I.fr.nec x G n) fun y' hy' => ?_
    obtain ⟨y, rfl⟩ := I.fr.w.surjective y'
    rw [hJ, hn y ((I.fr.rel _ _).mpr hy'), Option.map_some, I.ev]
  · rw [show M.nuVal x G J = none from dif_neg h, Option.map_none, Model.nuVal, dif_neg]
    rintro ⟨n', hn'⟩
    obtain ⟨n, rfl⟩ := (I.fr.nec x G).surjective n'
    refine h ⟨n, fun y hy => ?_⟩
    have k := hn' (I.fr.w y) ((I.fr.rel _ _).mp hy)
    rw [hJ, ← I.ev n y hy] at k
    exact Option.map_injective I.fr.obj_injective (by rw [k]; rfl)

/-- ⭐**A possible object from its contents**, along the isomorphism. -/
theorem diaVal_map {x : M.frame.W} {G : SemTy M.frame.W} {E : M.frame.W → Prop}
    {E' : M'.frame.W → Prop} {J : M.frame.W → Option M.frame.Obj}
    {J' : M'.frame.W → Option M'.frame.Obj} (hE : ∀ y, E' (I.fr.w y) ↔ E y)
    (hJ : ∀ y, J' (I.fr.w y) = (J y).map I.fr.obj) :
    M'.diaVal (I.fr.w x) (G.map I.fr.w) E' J' = (M.diaVal x G E J).map I.fr.obj := by
  by_cases h : ∃ q : M.frame.Pos x G, (∀ y, M.ext q y ↔ M.frame.R x y ∧ E y) ∧
      ∀ y hy, J y = some ⟨y, G.inst 0 y, M.cont q y hy⟩
  · obtain ⟨q, he, hq⟩ := h
    rw [M.diaVal_spec he hq, Option.map_some]
    refine M'.diaVal_spec (q := I.fr.pos x G q) (fun y' => ?_) fun y' hy' => ?_
    · obtain ⟨y, rfl⟩ := I.fr.w.surjective y'
      rw [← I.ext, he, I.fr.rel, hE]
    · obtain ⟨y, rfl⟩ := I.fr.w.surjective y'
      rw [hJ, hq y ((I.ext q y).mpr hy'), Option.map_some, I.cont]
  · rw [show M.diaVal x G E J = none from dif_neg h, Option.map_none, Model.diaVal, dif_neg]
    rintro ⟨q', he', hq'⟩
    obtain ⟨q, rfl⟩ := (I.fr.pos x G).surjective q'
    refine h ⟨q, fun y => ?_, fun y hy => ?_⟩
    · rw [I.ext, he', ← I.fr.rel, hE]
    · have k := hq' (I.fr.w y) ((I.ext q y).mp hy)
      rw [hJ, ← I.cont q y hy] at k
      exact Option.map_injective I.fr.obj_injective (by rw [k]; rfl)

end Model.Iso

/-! ## Values of terms -/

/-- A function of base arguments, along the isomorphism. -/
def FrameIso.fobj {F : Frame.{u} σ} {F' : Frame.{v} σ} (J : FrameIso F F') (n : ℕ)
    (G : F.FObj n) : F'.FObj n :=
  ⟨J.w G.1, fun a => J.d G.1 (G.2 fun i => (J.d G.1).symm (a i))⟩

/-- A predicate of base arguments, along the isomorphism. -/
def FrameIso.robj {F : Frame.{u} σ} {F' : Frame.{v} σ} (J : FrameIso F F') (n : ℕ)
    (P : F.RObj n) : F'.RObj n :=
  ⟨J.w P.1, fun a => P.2 fun i => (J.d P.1).symm (a i)⟩

theorem Equiv.symm_comp_cons {α : Type u} {β : Type v} (e : α ≃ β) {n : ℕ} (d : α)
    (args : Fin n → β) :
    (fun i => e.symm ((Fin.cons (e d) args : Fin (n + 1) → β) i)) =
      (Fin.cons d (fun i => e.symm (args i)) : Fin (n + 1) → α) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

theorem FrameIso.as_base {F : Frame.{u} σ} {F' : Frame.{v} σ} (J : FrameIso F F') (x : F.W)
    (o : F.Obj) :
    (Frame.Obj.as x .base o).map (J.d x) = Frame.Obj.as (J.w x) .base (J.obj o) :=
  J.as_map x .base o

open Classical in
mutual
  theorem Func.interp_map : ∀ {V : View} {n : ℕ} (g : Func σ V n) (η : Env M),
      Func.interp (η.map I) g = (Func.interp η g).map (I.fr.fobj n)
    | V, _, .F f, η => by
        simp only [Func.interp, Option.map_some, FrameIso.fobj, I.funcI, Equiv.apply_symm_apply]
        rfl
    | _, _, .eval g t, η => by
        simp only [Func.interp, Func.interp_map g η, Term.interp_map t η]
        cases Func.interp η g with
        | none => rfl
        | some G =>
            cases Term.interp η t with
            | none => rfl
            | some o =>
                simp only [Option.map_some, Option.bind_some]
                change (Frame.Obj.as (I.fr.w G.1) .base (I.fr.obj o)).map _ = _
                rw [← I.fr.as_base]
                cases Frame.Obj.as G.1 .base o with
                | none => rfl
                | some d =>
                    simp only [Option.map_some, FrameIso.fobj, Equiv.symm_comp_cons]

  /-- ⭐**A term keeps its value along the isomorphism.** -/
  theorem Term.interp_map : ∀ {V : View} {T : Ty} (t : Term σ V T) (η : Env M),
      Term.interp (η.map I) t = (Term.interp η t).map I.fr.obj
    | _, _, .var a _, η => Env.get_map I η a
    | _, _, .func f, η => by
        simp only [Term.interp, Func.interp_map f η]
        cases Func.interp η f with
        | none => rfl
        | some G =>
            simp only [Option.map_some, FrameIso.fobj]
            rw [Subsingleton.elim (fun i => (I.fr.d G.1).symm (Fin.elim0 i)) Fin.elim0]
            rfl
    | _, _, .unit, _ => rfl
    | _, _, .pair s t, η => by
        simp only [Term.interp, Term.interp_map s η, Term.interp_map t η]
        cases Term.interp η s with
        | none => rfl
        | some o₁ =>
            cases Term.interp η t with
            | none => rfl
            | some o₂ => exact (I.fr.pair_map o₁ o₂).symm
    | V, _, .nutm (B := B) t, η => by
        simp only [Term.interp]
        rw [Env.semB_map]
        exact I.nuVal_map fun y => by rw [← Env.push_map]; exact Term.interp_map t _
    | _, _, .atm _ _ u, η => by
        simp only [Term.interp, Term.interp_map u η]
        cases Term.interp η u with
        | none => rfl
        | some o => rfl
    | V, _, .diatm (A := A) x _ _ u, η => by
        simp only [Term.interp]
        rw [Env.semB_map]
        refine I.diaVal_map (fun y => ?_) fun y => ?_
        · rw [← Env.push_map, Env.get_map, Option.isSome_map]
        · rw [← Env.push_map]; exact Term.interp_map u _
end

/-- A relation application keeps its predicate along the isomorphism. -/
theorem Rel.interp_map : ∀ {V : View} {n : ℕ} (ρ : Rel σ V n) (η : Env M),
    Rel.interp (η.map I) ρ = (Rel.interp η ρ).map (I.fr.robj n)
  | V, _, .R r, η => by
      simp only [Rel.interp, Option.map_some, FrameIso.robj]
      congr
      funext a
      rw [I.relI]
      simp only [Equiv.apply_symm_apply]
      rfl
  | _, _, .eval ρ t, η => by
      simp only [Rel.interp, Rel.interp_map ρ η, Term.interp_map I t η]
      cases Rel.interp η ρ with
      | none => rfl
      | some P =>
          cases Term.interp η t with
          | none => rfl
          | some o =>
              simp only [Option.map_some, Option.bind_some]
              change (Frame.Obj.as (I.fr.w P.1) .base (I.fr.obj o)).map _ = _
              rw [← I.fr.as_base]
              cases Frame.Obj.as P.1 .base o with
              | none => rfl
              | some d =>
                  simp only [Option.map_some, FrameIso.robj, Equiv.symm_comp_cons]

/-! ## Truth -/

/-- ⭐⭐**Invariance under isomorphism**: a formula is true in an environment iff it is true in
    the environment's image. -/
theorem sat_map : ∀ {Γ : Ctx} (φ : WFF σ Γ) (η : Env M), sat (η.map I) φ ↔ sat η φ
  | _, .atom ρ, η => by
      simp only [sat, Rel.interp_map I ρ η]
      cases Rel.interp η ρ with
      | none => simp
      | some P =>
          simp only [Option.map_some, Option.some.injEq, exists_eq_left', FrameIso.robj]
          rw [Subsingleton.elim (fun i => (I.fr.d P.1).symm (Fin.elim0 i)) Fin.elim0]
  | _, .eq s t, η => by
      simp only [sat, Term.interp_map I s η, Term.interp_map I t η]
      constructor
      · rintro ⟨o', h₁, h₂⟩
        obtain ⟨o₁, e₁, rfl⟩ := Option.map_eq_some_iff.mp h₁
        obtain ⟨o₂, e₂, e⟩ := Option.map_eq_some_iff.mp h₂
        obtain rfl := I.fr.obj_injective e
        exact ⟨_, e₁, e₂⟩
      · rintro ⟨o, h₁, h₂⟩
        exact ⟨I.fr.obj o, by rw [h₁]; rfl, by rw [h₂]; rfl⟩
  | _, .top, _ => Iff.rfl
  | _, .bot, _ => Iff.rfl
  | _, .and φ ψ, η => and_congr (sat_map φ η) (sat_map ψ η)
  | _, .or φ ψ, η => or_congr (sat_map φ η) (sat_map ψ η)
  | _, .imp φ ψ, η => imp_congr (sat_map φ η) (sat_map ψ η)
  | Γ, .all T _ φ, η => by
      simp only [sat]
      refine (I.fr.forall_dom (x := η.world Γ.focus) (Env.sem_map I η T)
        (fun o => sat ((η.map I).set ⟨Γ.focus, .bnd Γ.sd⟩ o) φ)).trans ?_
      exact forall_congr' fun a => by rw [← Env.set_map]; exact sat_map φ _
  | Γ, .ex T _ φ, η => by
      simp only [sat]
      refine (I.fr.exists_dom (x := η.world Γ.focus) (Env.sem_map I η T)
        (fun o => sat ((η.map I).set ⟨Γ.focus, .bnd Γ.sd⟩ o) φ)).trans ?_
      exact exists_congr fun a => by rw [← Env.set_map]; exact sat_map φ _
  | Γ, .nu m _ φ, η => by
      simp only [sat]
      constructor
      · intro h y hy
        have k := h (I.fr.w y) ((I.fr.rel _ _).mp hy)
        rwa [← Env.push_map, sat_map φ] at k
      · intro h y' hy'
        obtain ⟨y, rfl⟩ := I.fr.w.surjective y'
        rw [← Env.push_map, sat_map φ]
        exact h y ((I.fr.rel _ _).mpr hy')
  | _, .goto _ _ φ, η => sat_map φ η
  | _, .opn y _ φ, η => by
      simp only [sat, Env.get_map, Option.isSome_map]
      exact and_congr Iff.rfl (sat_map φ η)

/-! ## Validity -/

/-- ⭐**Fitting a tree is kept** along the isomorphism. -/
theorem Env.fits_map (η : Env M) (L : Tree) : (η.map I).Fits L ↔ η.Fits L := by
  have hd : ∀ r T, (∃ x : M'.frame.Dom ((η.map I).world r.pos) ((η.map I).sem T),
      (η.map I).root r = some ⟨_, _, x⟩) ↔
      ∃ x : M.frame.Dom (η.world r.pos) (η.sem T), η.root r = some ⟨_, _, x⟩ := fun r T => by
    refine (I.fr.exists_dom (x := η.world r.pos) (Env.sem_map I η T)
      (fun o => (η.root r).map I.fr.obj = some o)).trans ?_
    refine exists_congr fun a => ⟨fun h => ?_, fun h => by rw [h]; rfl⟩
    exact Option.map_injective I.fr.obj_injective (by rw [h]; rfl)
  constructor
  · intro h
    refine ⟨fun p b hp hb => (I.fr.rel _ _).mpr (h.up p b hp hb), fun r T hr =>
      (hd r T).mp (h.decl r T hr), fun y hy => ?_⟩
    have k := h.opened y hy
    rwa [Env.get_map, Option.isSome_map] at k
  · intro h
    refine ⟨fun p b hp hb => (I.fr.rel _ _).mp (h.up p b hp hb), fun r T hr =>
      (hd r T).mpr (h.decl r T hr), fun y hy => ?_⟩
    rw [Env.get_map, Option.isSome_map]
    exact h.opened y hy

/-- ⭐**Every environment of the second model is an image.** -/
theorem Env.map_surjective (η' : Env M') : ∃ η : Env M, η.map I = η' := by
  choose g hg using I.fr.obj_surjective
  refine ⟨⟨fun p => I.fr.w.symm (η'.world p), fun r => (η'.root r).map g⟩, ?_⟩
  obtain ⟨world, root⟩ := η'
  simp only [Env.map, Env.mk.injEq, Equiv.apply_symm_apply, Option.map_map, true_and]
  refine funext fun r => ?_
  cases root r with
  | none => rfl
  | some o => exact congrArg some (hg o)

include I in
/-- ⭐⭐**Validity on a tree is kept**: isomorphic models satisfy the same consequences, from
    hypotheses at places of the tree. -/
theorem Model.Iso.valid_iff {Γ : Ctx} (S : Set (HypAt σ Γ)) (φ : WFF σ Γ) :
    (∀ η : Env M, η.Fits Γ.tree → (∀ x ∈ S, sat η x.fml) → sat η φ) ↔
      (∀ η' : Env M', η'.Fits Γ.tree → (∀ x ∈ S, sat η' x.fml) → sat η' φ) := by
  constructor
  · intro h η' hf hS
    obtain ⟨η, rfl⟩ := Env.map_surjective I η'
    rw [Env.fits_map] at hf
    rw [sat_map]
    exact h η hf fun x hx => (sat_map I x.fml η).mp (hS x hx)
  · intro h η hf hS
    rw [← sat_map I]
    exact h (η.map I) ((Env.fits_map I η _).mpr hf) fun x hx => (sat_map I x.fml η).mpr (hS x hx)

include I in
/-- ⭐⭐**Henkin's condition is kept**: every term has a value in one model iff in the other. -/
theorem Model.Iso.full_iff : M.Full ↔ M'.Full := by
  constructor
  · intro h V T t η' hf
    obtain ⟨η, rfl⟩ := Env.map_surjective I η'
    rw [Term.interp_map, Option.isSome_map]
    exact h V T t η ((Env.fits_map I η _).mp hf)
  · intro h V T t η hf
    have k := h V T t (η.map I) ((Env.fits_map I η _).mpr hf)
    rwa [Term.interp_map, Option.isSome_map] at k

/-! ## The identity -/

/-- The identity isomorphism of a frame (the necessary and possible objects cast, `SemTy.map id`
    being the identity only propositionally). -/
def FrameIso.refl (F : Frame.{u} σ) : FrameIso F F where
  w := Equiv.refl _
  rel _ _ := Iff.rfl
  d _ := Equiv.refl _
  nec x G := Equiv.cast (congrArg (F.Nec x) (SemTy.map_id G).symm)
  pos x G := Equiv.cast (congrArg (F.Pos x) (SemTy.map_id G).symm)

section Refl

variable {F : Frame.{u} σ}

theorem Frame.Obj.prod_eq {x : F.W} {S S' T T' : SemTy F.W} {b : F.Dom x S} {b' : F.Dom x S'}
    {c : F.Dom x T} {c' : F.Dom x T'} (h₁ : (⟨x, S, b⟩ : F.Obj) = ⟨x, S', b'⟩)
    (h₂ : (⟨x, T, c⟩ : F.Obj) = ⟨x, T', c'⟩) :
    (⟨x, .prod S T, ((b, c) : F.Dom x S × F.Dom x T)⟩ : F.Obj) =
      ⟨x, .prod S' T', ((b', c') : F.Dom x S' × F.Dom x T')⟩ := by
  cases h₁; cases h₂; rfl

theorem Frame.Obj.at_eq {x v : F.W} {S S' : SemTy F.W} {b : F.Dom v S} {b' : F.Dom v S'}
    (h : (⟨v, S, b⟩ : F.Obj) = ⟨v, S', b'⟩) :
    (⟨x, .at v S, b⟩ : F.Obj) = ⟨x, .at v S', b'⟩ := by
  cases h; rfl

theorem Frame.Obj.atB_eq {x : F.W} {i : ℕ} {S S' : SemTy F.W} {b : F.Dom x S}
    {b' : F.Dom x S'} (h : (⟨x, S, b⟩ : F.Obj) = ⟨x, S', b'⟩) :
    (⟨x, .atB i S, b⟩ : F.Obj) = ⟨x, .atB i S', b'⟩ := by
  cases h; rfl

theorem Frame.Obj.nu_cast {x : F.W} {B B' : SemTy F.W} (e : B = B') (a : F.Nec x B) :
    (⟨x, .nu B', cast (congrArg (F.Nec x) e) a⟩ : F.Obj) = ⟨x, .nu B, a⟩ := by
  subst e; rfl

theorem Frame.Obj.dia_cast {x : F.W} {A A' : SemTy F.W} (e : A = A') (a : F.Pos x A) :
    (⟨x, .dia A', cast (congrArg (F.Pos x) e) a⟩ : F.Obj) = ⟨x, .dia A, a⟩ := by
  subst e; rfl

/-- The identity isomorphism is the identity on objects. -/
theorem FrameIso.refl_obj : ∀ (x : F.W) (S : SemTy F.W) (a : F.Dom x S),
    (FrameIso.refl F).obj ⟨x, S, a⟩ = ⟨x, S, a⟩
  | _, .base, _ => rfl
  | _, .unit, a => by cases a; rfl
  | x, .prod S T, a => Frame.Obj.prod_eq (refl_obj x S a.1) (refl_obj x T a.2)
  | _, .nu B, a => Frame.Obj.nu_cast (SemTy.map_id B).symm a
  | x, .at v S, a => Frame.Obj.at_eq (x := x) (refl_obj v S a)
  | x, .atB _ S, a => Frame.Obj.atB_eq (refl_obj x S a)
  | _, .dia A, a => Frame.Obj.dia_cast (SemTy.map_id A).symm a

end Refl

theorem Model.ev_cast (N : Model.{u} σ) {x y : N.frame.W} {G G' : SemTy N.frame.W} (e : G = G')
    (n : N.frame.Nec x G) (h : N.frame.R x y) :
    (⟨x, G'.inst 0 y, N.ev (cast (congrArg (N.frame.Nec x) e) n) y h⟩ : N.frame.Obj) =
      ⟨x, G.inst 0 y, N.ev n y h⟩ := by
  subst e; rfl

theorem Model.ext_cast (N : Model.{u} σ) {x y : N.frame.W} {G G' : SemTy N.frame.W} (e : G = G')
    (p : N.frame.Pos x G) : N.ext p y ↔ N.ext (cast (congrArg (N.frame.Pos x) e) p) y := by
  subst e; rfl

theorem Model.cont_cast (N : Model.{u} σ) {x y : N.frame.W} {G G' : SemTy N.frame.W}
    (e : G = G') (p : N.frame.Pos x G) (h : N.ext p y) (h' : N.ext (cast (congrArg _ e) p) y) :
    (⟨y, G'.inst 0 y, N.cont (cast (congrArg (N.frame.Pos x) e) p) y h'⟩ : N.frame.Obj) =
      ⟨y, G.inst 0 y, N.cont p y h⟩ := by
  subst e; rfl

/-- ⭐**The identity isomorphism of a model**: the notion is not vacuous. -/
def Model.Iso.refl (N : Model.{u} σ) : N.Iso N where
  fr := FrameIso.refl N.frame
  relI _ _ _ := Iff.rfl
  funcI _ _ _ := rfl
  ev n _ h := (FrameIso.refl_obj _ _ _).trans
    (N.ev_cast (SemTy.map_id _).symm n h).symm
  ext p _ := N.ext_cast (SemTy.map_id _).symm p
  cont p _ h := (FrameIso.refl_obj _ _ _).trans
    (N.cont_cast (SemTy.map_id _).symm p h _).symm

end V14
