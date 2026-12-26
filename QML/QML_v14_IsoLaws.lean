import QML.QML_v14_Iso
import QML.QML_v14_Onto

/-!
# QML v14 — the model class is closed under isomorphism

`QML_v14_Iso` shows that truth and validity are kept along an isomorphism of models
(`sat_map`, `Model.Iso.valid_iff`).  Semantic consequence (`Entails`) ranges over models that
are closed (`Model.Closed`) and meet the strong laws in force (`Model.Laws`); here both
conditions are carried along an isomorphism, so the class `Entails` ranges over is closed under
isomorphism (`Model.Iso.closed`, `Model.Iso.laws`).

* Every map of references into the image is the image of one (`FrameIso.comp_surj`): a law's
  condition at `ws'` is read at `w.symm ∘ ws'` in the source.
* The laws' rows are carried by four generic transfers: onto at a value pair (`box_onto`), onto
  at a content (`dia_onto`), lifts (`lift_box`, `lift_dia`) and D's injectivity rows
  (`inj_box`, `inj_dia`).
* Closure: a combinator's value along the isomorphism (`Comb.eval_map`), as `Term.interp_map`.
-/

namespace V14

universe u v

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-! ## Frames -/

/-- A map of worlds commutes with naming a binder's world. -/
theorem RefMap.upd_comp {W : Type u} {W' : Type v} (f : W → W') (ws : WRef → W) (c : Pos)
    (x : W) : RefMap.upd (f ∘ ws) c (f x) = f ∘ RefMap.upd ws c x := by
  funext r
  simp only [RefMap.upd, Function.comp]
  split_ifs <;> rfl

/-- An `@`-object's equation does not depend on the world it is held at. -/
theorem Frame.Obj.at_rehome {F : Frame.{u} σ} {x y v : F.W} {S S' : SemTy F.W}
    {b : F.Dom v S} {c : F.Dom v S'}
    (h : (⟨x, .at v S, b⟩ : F.Obj) = ⟨x, .at v S', c⟩) :
    (⟨y, .at v S, b⟩ : F.Obj) = ⟨y, .at v S', c⟩ := by
  obtain ⟨-, h⟩ := Sigma.mk.inj_iff.mp h
  obtain ⟨h₁, h₂⟩ := Sigma.mk.inj_iff.mp (eq_of_heq h)
  cases h₁
  cases h₂
  rfl

namespace FrameIso

variable {F : Frame.{u} σ} {F' : Frame.{v} σ} (J : FrameIso F F')

/-- Every map of references into the image is the image of one. -/
theorem comp_surj (ws' : WRef → F'.W) : ∃ ws : WRef → F.W, J.w ∘ ws = ws' :=
  ⟨J.w.symm ∘ ws', by funext r; simp⟩

/-- The value pairs of an axiom, across the isomorphism. -/
theorem relK : ∀ (k : Kind) (a b : F.W), F.RelK k a b ↔ F'.RelK k (J.w a) (J.w b)
  | .edge, a, b => J.rel a b
  | .loop, a, b => by simp only [Frame.RelK, J.w.apply_eq_iff_eq, J.rel]
  | .conv, a, b => by simp only [Frame.RelK, J.rel]
  | .ser, _, _ => Iff.rfl
  | .comp, _, _ => Iff.rfl
  | .eucl, _, _ => Iff.rfl

/-- A map of references respecting a tree's arrows in the image respects them in the source. -/
theorem arrows {L : Tree} (ws : WRef → F.W)
    (h : ∀ a b, L.ArrowW a b → F'.R ((J.w ∘ ws) a) ((J.w ∘ ws) b)) :
    ∀ a b, L.ArrowW a b → F.R (ws a) (ws b) :=
  fun a b hab => (J.rel _ _).mpr (h a b hab)

end FrameIso

/-! ## The laws' rows -/

namespace Model.Iso

variable {M : Model.{u} σ} {M' : Model.{v} σ} (I : M.Iso M')

/-- Onto at a value pair, along the isomorphism. -/
theorem box_onto {X y : M.frame.W} {G : SemTy M.frame.W} {G' : SemTy M'.frame.W}
    (e : G.map I.fr.w = G')
    (H : ∀ x : M.frame.Dom X (G.inst 0 y), ∃ n : M.frame.Nec X G, ∀ h, M.ev n y h = x) :
    ∀ x' : M'.frame.Dom (I.fr.w X) (G'.inst 0 (I.fr.w y)),
      ∃ n' : M'.frame.Nec (I.fr.w X) G', ∀ h, M'.ev n' (I.fr.w y) h = x' := by
  subst e
  have key : ∀ x : M.frame.Dom X (G.inst 0 y),
      ∃ n' : M'.frame.Nec (I.fr.w X) (G.map I.fr.w), ∀ h,
        (⟨I.fr.w X, (G.map I.fr.w).inst 0 (I.fr.w y), M'.ev n' (I.fr.w y) h⟩ :
          M'.frame.Obj) = I.fr.obj ⟨X, G.inst 0 y, x⟩ := by
    intro x
    obtain ⟨n, hn⟩ := H x
    refine ⟨I.fr.nec X G n, fun h => ?_⟩
    rw [← hn ((I.fr.rel _ _).mpr h), I.ev]
  intro x'
  obtain ⟨n', hn'⟩ := (I.fr.forall_dom (SemTy.map_inst I.fr.w 0 y G).symm
    (fun o => ∃ n' : M'.frame.Nec (I.fr.w X) (G.map I.fr.w), ∀ h,
      (⟨I.fr.w X, (G.map I.fr.w).inst 0 (I.fr.w y), M'.ev n' (I.fr.w y) h⟩ :
        M'.frame.Obj) = o)).mpr key x'
  exact ⟨n', fun h => Frame.Obj.mk_inj (hn' h)⟩

/-- Onto at a content, along the isomorphism. -/
theorem dia_onto {X y : M.frame.W} {G : SemTy M.frame.W} {G' : SemTy M'.frame.W}
    (e : G.map I.fr.w = G')
    (H : ∀ x : M.frame.Dom y (G.inst 0 y),
      ∃ p : M.frame.Pos X G, ∃ h : M.ext p y, M.cont p y h = x) :
    ∀ x' : M'.frame.Dom (I.fr.w y) (G'.inst 0 (I.fr.w y)),
      ∃ p' : M'.frame.Pos (I.fr.w X) G', ∃ h : M'.ext p' (I.fr.w y),
        M'.cont p' (I.fr.w y) h = x' := by
  subst e
  have key : ∀ x : M.frame.Dom y (G.inst 0 y),
      ∃ p' : M'.frame.Pos (I.fr.w X) (G.map I.fr.w), ∃ h : M'.ext p' (I.fr.w y),
        (⟨I.fr.w y, (G.map I.fr.w).inst 0 (I.fr.w y), M'.cont p' (I.fr.w y) h⟩ :
          M'.frame.Obj) = I.fr.obj ⟨y, G.inst 0 y, x⟩ := by
    intro x
    obtain ⟨p, h, hp⟩ := H x
    refine ⟨I.fr.pos X G p, (I.ext p y).mp h, ?_⟩
    rw [← hp, I.cont]
  intro x'
  obtain ⟨p', h, hp'⟩ := (I.fr.forall_dom (SemTy.map_inst I.fr.w 0 y G).symm
    (fun o => ∃ p' : M'.frame.Pos (I.fr.w X) (G.map I.fr.w), ∃ h : M'.ext p' (I.fr.w y),
      (⟨I.fr.w y, (G.map I.fr.w).inst 0 (I.fr.w y), M'.cont p' (I.fr.w y) h⟩ :
        M'.frame.Obj) = o)).mpr key x'
  exact ⟨p', h, Frame.Obj.mk_inj hp'⟩

/-- A lift of `□`-objects, along the isomorphism. -/
theorem lift_box {X T : M.frame.W} {S : SemTy M.frame.W} {S' : SemTy M'.frame.W}
    (e : S.map I.fr.w = S')
    (H : ∀ x : M.frame.Nec T (.atB 0 S), ∃ n : M.frame.Nec X (.atB 0 S),
      ∀ u (hv : M.frame.R T u) (hw : M.frame.R X u), M.ev n u hw = M.ev x u hv) :
    ∀ x' : M'.frame.Nec (I.fr.w T) (.atB 0 S'), ∃ n' : M'.frame.Nec (I.fr.w X) (.atB 0 S'),
      ∀ u (hv : M'.frame.R (I.fr.w T) u) (hw : M'.frame.R (I.fr.w X) u),
        M'.ev n' u hw = M'.ev x' u hv := by
  subst e
  intro x'
  obtain ⟨x, rfl⟩ := (I.fr.nec T (.atB 0 S)).surjective x'
  obtain ⟨n, hn⟩ := H x
  refine ⟨I.fr.nec X (.atB 0 S) n, fun u' hv hw => ?_⟩
  obtain ⟨u, rfl⟩ := I.fr.w.surjective u'
  have h₁ := I.ev n u ((I.fr.rel _ _).mpr hw)
  have h₂ := I.ev x u ((I.fr.rel _ _).mpr hv)
  rw [hn u ((I.fr.rel _ _).mpr hv)] at h₁
  exact Frame.Obj.mk_inj (h₁.symm.trans (Frame.Obj.at_rehome (y := I.fr.w X) h₂))

/-- A lift of possible objects, along the isomorphism. -/
theorem lift_dia {X T : M.frame.W} {G : SemTy M.frame.W} {G' : SemTy M'.frame.W}
    (e : G.map I.fr.w = G')
    (H : ∀ x : M.frame.Pos T G, ∃ p : M.frame.Pos X G, ∀ u, M.frame.R T u →
      (M.ext p u ↔ M.ext x u) ∧ ∀ hp hx, M.cont p u hp = M.cont x u hx) :
    ∀ x' : M'.frame.Pos (I.fr.w T) G', ∃ p' : M'.frame.Pos (I.fr.w X) G',
      ∀ u, M'.frame.R (I.fr.w T) u →
        (M'.ext p' u ↔ M'.ext x' u) ∧ ∀ hp hx, M'.cont p' u hp = M'.cont x' u hx := by
  subst e
  intro x'
  obtain ⟨x, rfl⟩ := (I.fr.pos T G).surjective x'
  obtain ⟨p, hp⟩ := H x
  refine ⟨I.fr.pos X G p, fun u' hu' => ?_⟩
  obtain ⟨u, rfl⟩ := I.fr.w.surjective u'
  obtain ⟨he, hc⟩ := hp u ((I.fr.rel _ _).mpr hu')
  refine ⟨(I.ext p u).symm.trans (he.trans (I.ext x u)), fun h₁ h₂ => ?_⟩
  have k₁ := I.cont p u ((I.ext p u).mpr h₁)
  have k₂ := I.cont x u ((I.ext x u).mpr h₂)
  rw [hc _ ((I.ext x u).mpr h₂)] at k₁
  exact Frame.Obj.mk_inj (k₁.symm.trans k₂)

/-- Injectivity of values at a successor, along the isomorphism. -/
theorem inj_box {X y : M.frame.W} {G : SemTy M.frame.W} {G' : SemTy M'.frame.W}
    (e : G.map I.fr.w = G') (hy : M.frame.R X y)
    (H : ∀ x z : M.frame.Nec X G, M.ev z y hy = M.ev x y hy → z = x) :
    ∀ x' z' : M'.frame.Nec (I.fr.w X) G',
      M'.ev z' (I.fr.w y) ((I.fr.rel _ _).mp hy) = M'.ev x' (I.fr.w y) ((I.fr.rel _ _).mp hy) →
        z' = x' := by
  subst e
  intro x' z' h
  obtain ⟨x, rfl⟩ := (I.fr.nec X G).surjective x'
  obtain ⟨z, rfl⟩ := (I.fr.nec X G).surjective z'
  refine congrArg _ (H x z (Frame.Obj.mk_inj (I.fr.obj_injective ?_)))
  rw [I.ev, I.ev, h]

/-- Injectivity of contents at a successor, along the isomorphism. -/
theorem inj_dia {X y : M.frame.W} {G : SemTy M.frame.W} {G' : SemTy M'.frame.W}
    (e : G.map I.fr.w = G')
    (H : ∀ x z : M.frame.Pos X G, ∀ (hz : M.ext z y) (hx : M.ext x y),
      M.cont z y hz = M.cont x y hx → z = x) :
    ∀ x' z' : M'.frame.Pos (I.fr.w X) G', ∀ (hz : M'.ext z' (I.fr.w y))
      (hx : M'.ext x' (I.fr.w y)), M'.cont z' (I.fr.w y) hz = M'.cont x' (I.fr.w y) hx →
        z' = x' := by
  subst e
  intro x' z' hz hx h
  obtain ⟨x, rfl⟩ := (I.fr.pos X G).surjective x'
  obtain ⟨z, rfl⟩ := (I.fr.pos X G).surjective z'
  refine congrArg _ (H x z ((I.ext z y).mpr hz) ((I.ext x y).mpr hx)
    (Frame.Obj.mk_inj (I.fr.obj_injective ?_)))
  rw [I.cont, I.cont, h]

/-- Extension, along the isomorphism. -/
theorem diaLe {X : M.frame.W} {G : SemTy M.frame.W} {p c : M.frame.Pos X G}
    (h : M.DiaLe p c) : M'.DiaLe (I.fr.pos X G p) (I.fr.pos X G c) := by
  intro u' hu'
  obtain ⟨u, rfl⟩ := I.fr.w.surjective u'
  obtain ⟨hc, ec⟩ := h u ((I.ext p u).mpr hu')
  refine ⟨(I.ext c u).mp hc, ?_⟩
  have k₁ := I.cont c u hc
  have k₂ := I.cont p u ((I.ext p u).mpr hu')
  rw [ec] at k₁
  exact Frame.Obj.mk_inj (k₁.symm.trans k₂)

/-- Gluing, along the isomorphism. -/
theorem glue {X y : M.frame.W} {G : SemTy M.frame.W} {G' : SemTy M'.frame.W}
    (e : G.map I.fr.w = G') (H : M.GlueAt X y G) : M'.GlueAt (I.fr.w X) (I.fr.w y) G' := by
  subst e
  intro x' z' hz hx h
  obtain ⟨x, rfl⟩ := (I.fr.pos X G).surjective x'
  obtain ⟨z, rfl⟩ := (I.fr.pos X G).surjective z'
  obtain ⟨c, h₁, h₂⟩ := H x z ((I.ext z y).mpr hz) ((I.ext x y).mpr hx)
    (Frame.Obj.mk_inj (I.fr.obj_injective (by rw [I.cont, I.cont, h])))
  exact ⟨I.fr.pos X G c, I.diaLe h₁, I.diaLe h₂⟩

/-- A pair's equation gives its first component's. -/
theorem _root_.V14.Frame.Obj.prod_fst {F : Frame.{u} σ} {v : F.W} {S T S' T' : SemTy F.W}
    {a : F.Dom v S} {b : F.Dom v T} {q : F.Dom v (.prod S' T')}
    (h : (⟨v, .prod S T, ((a, b) : F.Dom v S × F.Dom v T)⟩ : F.Obj) = ⟨v, .prod S' T', q⟩) :
    (⟨v, S, a⟩ : F.Obj) = ⟨v, S', q.1⟩ := by
  obtain ⟨-, h⟩ := Sigma.mk.inj_iff.mp h
  obtain ⟨h₁, h₂⟩ := Sigma.mk.inj_iff.mp (eq_of_heq h)
  injection h₁ with e₁ e₂
  subst e₁ e₂
  cases h₂
  rfl

/-- A pair's equation gives its second component's. -/
theorem _root_.V14.Frame.Obj.prod_snd {F : Frame.{u} σ} {v : F.W} {S T S' T' : SemTy F.W}
    {a : F.Dom v S} {b : F.Dom v T} {q : F.Dom v (.prod S' T')}
    (h : (⟨v, .prod S T, ((a, b) : F.Dom v S × F.Dom v T)⟩ : F.Obj) = ⟨v, .prod S' T', q⟩) :
    (⟨v, T, b⟩ : F.Obj) = ⟨v, T', q.2⟩ := by
  obtain ⟨-, h⟩ := Sigma.mk.inj_iff.mp h
  obtain ⟨h₁, h₂⟩ := Sigma.mk.inj_iff.mp (eq_of_heq h)
  injection h₁ with e₁ e₂
  subst e₁ e₂
  cases h₂
  rfl

/-- Pairing, along the isomorphism. -/
theorem pair {X y : M.frame.W} {G H : SemTy M.frame.W} {G' H' : SemTy M'.frame.W}
    (eG : G.map I.fr.w = G') (eH : H.map I.fr.w = H') (P : M.PairAt X y G H) :
    M'.PairAt (I.fr.w X) (I.fr.w y) G' H' := by
  subst eG eH
  obtain ⟨P, e, he⟩ := P
  refine ⟨fun x' z' hz hx => ?_, I.fr.pos X .unit e, fun u' hu' => ?_⟩
  · obtain ⟨x, rfl⟩ := (I.fr.pos X G).surjective x'
    obtain ⟨z, rfl⟩ := (I.fr.pos X H).surjective z'
    obtain ⟨c, h₁, h₂, h₃⟩ := P x z ((I.ext z y).mpr hz) ((I.ext x y).mpr hx)
    refine ⟨I.fr.pos X (.prod G H) c, fun u' hxu hzu => ?_, fun u' hc' => ?_, fun u' hc' => ?_⟩
    · obtain ⟨u, rfl⟩ := I.fr.w.surjective u'
      exact (I.ext c u).mp (h₁ u ((I.ext x u).mpr hxu) ((I.ext z u).mpr hzu))
    · obtain ⟨u, rfl⟩ := I.fr.w.surjective u'
      have hc := (I.ext c u).mpr hc'
      obtain ⟨hxu, ex⟩ := h₂ u hc
      refine ⟨(I.ext x u).mp hxu, ?_⟩
      have k₂ := Frame.Obj.prod_fst (I.cont c u hc)
      have k₃ := I.cont x u hxu
      rw [ex] at k₃
      exact Frame.Obj.mk_inj (k₃.symm.trans k₂)
    · obtain ⟨u, rfl⟩ := I.fr.w.surjective u'
      have hc := (I.ext c u).mpr hc'
      obtain ⟨hzu, ez⟩ := h₃ u hc
      refine ⟨(I.ext z u).mp hzu, ?_⟩
      have k₂ := Frame.Obj.prod_snd (I.cont c u hc)
      have k₃ := I.cont z u hzu
      rw [ez] at k₃
      exact Frame.Obj.mk_inj (k₃.symm.trans k₂)
  · obtain ⟨u, rfl⟩ := I.fr.w.surjective u'
    exact (I.ext e u).mp (he u ((I.fr.rel _ _).mpr hu'))

/-- An `@`-object's equation gives its body's. -/
theorem _root_.V14.Frame.Obj.at_strip {F : Frame.{u} σ} {x v : F.W} {S S' : SemTy F.W}
    {b : F.Dom v S} {c : F.Dom v S'}
    (h : (⟨x, .at v S, b⟩ : F.Obj) = ⟨x, .at v S', c⟩) : (⟨v, S, b⟩ : F.Obj) = ⟨v, S', c⟩ := by
  obtain ⟨-, h⟩ := Sigma.mk.inj_iff.mp h
  obtain ⟨h₁, h₂⟩ := Sigma.mk.inj_iff.mp (eq_of_heq h)
  injection h₁ with _ e
  subst e
  cases h₂
  rfl

/-- Extension, along the isomorphism. -/
theorem extAt {X y : M.frame.W} {G : SemTy M.frame.W} {G' : SemTy M'.frame.W}
    (e : G.map I.fr.w = G') (H : M.ExtAt X y G) : M'.ExtAt (I.fr.w X) (I.fr.w y) G' := by
  subst e
  intro x' hx'
  obtain ⟨x, rfl⟩ := (I.fr.pos X G).surjective x'
  obtain ⟨n, hn⟩ := H x ((I.ext x y).mpr hx')
  refine ⟨I.fr.nec X (.atB 0 G) n, fun u' hu' hxu' => ?_⟩
  obtain ⟨u, rfl⟩ := I.fr.w.surjective u'
  have hu := (I.fr.rel _ _).mpr hu'
  have hxu := (I.ext x u).mpr hxu'
  have h₁ := I.ev n u hu
  have h₂ := I.cont x u hxu
  rw [hn u hu hxu] at h₁
  have k := Frame.Obj.mk_inj ((Frame.Obj.at_strip h₁).symm.trans h₂)
  exact k

include I in
/-- ⭐⭐**The strong laws are kept along an isomorphism.** -/
theorem laws (hO : M.Laws) : M'.Laws where
  box {k} hs V B ws' harr hwf {v'} hk := by
    obtain ⟨ws, rfl⟩ := I.fr.comp_surj ws'
    obtain ⟨v, rfl⟩ := I.fr.w.surjective v'
    exact I.box_onto (SemTy.map_ofTyK _ _ _ _) (hO.box hs V B ws (I.fr.arrows ws harr) hwf
      ((I.fr.relK k (ws (.free V.focus)) v).mpr hk))
  dia {k} hs V A ws' harr hwf {v'} hk := by
    obtain ⟨ws, rfl⟩ := I.fr.comp_surj ws'
    obtain ⟨v, rfl⟩ := I.fr.w.surjective v'
    exact I.dia_onto (SemTy.map_ofTyK _ _ _ _) (hO.dia hs V A ws (I.fr.arrows ws harr) hwf
      ((I.fr.relK k (ws (.free V.focus)) v).mpr hk))
  liftB hs V A ws' harr {t} hl h₁ h₂ := by
    obtain ⟨ws, rfl⟩ := I.fr.comp_surj ws'
    exact I.lift_box (SemTy.map_ofTyK I.fr.w ws 1 A)
      (hO.liftB hs V A ws (I.fr.arrows ws harr) hl h₁ h₂)
  liftD hs V A ws' harr {t} hl h₁ h₂ := by
    obtain ⟨ws, rfl⟩ := I.fr.comp_surj ws'
    exact I.lift_dia (SemTy.map_ofTyK I.fr.w ws 1 A)
      (hO.liftD hs V A ws (I.fr.arrows ws harr) hl h₁ h₂)
  liftBE hs V A ws' harr {s} hl h₁ h₂ := by
    obtain ⟨ws, rfl⟩ := I.fr.comp_surj ws'
    exact I.lift_box (SemTy.map_ofTyK I.fr.w ws 1 A)
      (hO.liftBE hs V A ws (I.fr.arrows ws harr) hl h₁ h₂)
  liftDE hs V A ws' harr {s} hl h₁ h₂ := by
    obtain ⟨ws, rfl⟩ := I.fr.comp_surj ws'
    exact I.lift_dia (SemTy.map_ofTyK I.fr.w ws 1 A)
      (hO.liftDE hs V A ws (I.fr.arrows ws harr) hl h₁ h₂)
  boxD hD hs V B ws' harr hwf := by
    obtain ⟨ws, rfl⟩ := I.fr.comp_surj ws'
    obtain ⟨v, hv, H⟩ := hO.boxD hD hs V B ws (I.fr.arrows ws harr) hwf
    exact ⟨I.fr.w v, (I.fr.rel _ _).mp hv,
      I.box_onto (by rw [SemTy.map_ofTyK, RefMap.upd_comp]) H⟩
  diaD hD hs V A ws' harr hwf := by
    obtain ⟨ws, rfl⟩ := I.fr.comp_surj ws'
    obtain ⟨v, hv, H⟩ := hO.diaD hD hs V A ws (I.fr.arrows ws harr) hwf
    exact ⟨I.fr.w v, (I.fr.rel _ _).mp hv,
      I.dia_onto (by rw [SemTy.map_ofTyK, RefMap.upd_comp]) H⟩
  injBoxD hD hs V B ws' harr hwf := by
    obtain ⟨ws, rfl⟩ := I.fr.comp_surj ws'
    obtain ⟨v, hv, H⟩ := hO.injBoxD hD hs V B ws (I.fr.arrows ws harr) hwf
    exact ⟨I.fr.w v, (I.fr.rel _ _).mp hv,
      I.inj_box (by rw [SemTy.map_ofTyK, RefMap.upd_comp]) hv H⟩
  injDiaD hD hs V A ws' harr hwf := by
    obtain ⟨ws, rfl⟩ := I.fr.comp_surj ws'
    obtain ⟨v, hv, H⟩ := hO.injDiaD hD hs V A ws (I.fr.arrows ws harr) hwf
    exact ⟨I.fr.w v, (I.fr.rel _ _).mp hv,
      I.inj_dia (by rw [SemTy.map_ofTyK, RefMap.upd_comp]) H⟩
  glue {k} hs V A ws' harr hwf {v'} hk := by
    obtain ⟨ws, rfl⟩ := I.fr.comp_surj ws'
    obtain ⟨v, rfl⟩ := I.fr.w.surjective v'
    exact I.glue (SemTy.map_ofTyK _ _ _ _) (hO.glue hs V A ws (I.fr.arrows ws harr) hwf
      ((I.fr.relK k (ws (.free V.focus)) v).mpr hk))
  glueD hD hs V A ws' harr hwf := by
    obtain ⟨ws, rfl⟩ := I.fr.comp_surj ws'
    obtain ⟨v, hv, H⟩ := hO.glueD hD hs V A ws (I.fr.arrows ws harr) hwf
    exact ⟨I.fr.w v, (I.fr.rel _ _).mp hv,
      I.glue (by rw [SemTy.map_ofTyK, RefMap.upd_comp]) H⟩
  glueL {k} hs V A ws' harr {q} hl hwf u' hu' := by
    obtain ⟨ws, rfl⟩ := I.fr.comp_surj ws'
    obtain ⟨u, rfl⟩ := I.fr.w.surjective u'
    exact I.glue (by rw [SemTy.map_ofTyK, RefMap.upd_comp])
      (hO.glueL hs V A ws (I.fr.arrows ws harr) hl hwf u ((I.fr.rel _ _).mpr hu'))
  pair {k} hs V A B ws' harr hA hB {v'} hk := by
    obtain ⟨ws, rfl⟩ := I.fr.comp_surj ws'
    obtain ⟨v, rfl⟩ := I.fr.w.surjective v'
    exact I.pair (SemTy.map_ofTyK _ _ _ _) (SemTy.map_ofTyK _ _ _ _)
      (hO.pair hs V A B ws (I.fr.arrows ws harr) hA hB
        ((I.fr.relK k (ws (.free V.focus)) v).mpr hk))
  pairD hD hs V A B ws' harr hA hB := by
    obtain ⟨ws, rfl⟩ := I.fr.comp_surj ws'
    obtain ⟨v, hv, H⟩ := hO.pairD hD hs V A B ws (I.fr.arrows ws harr) hA hB
    exact ⟨I.fr.w v, (I.fr.rel _ _).mp hv,
      I.pair (by rw [SemTy.map_ofTyK, RefMap.upd_comp])
        (by rw [SemTy.map_ofTyK, RefMap.upd_comp]) H⟩
  pairL {k} hs V A B ws' harr {q} hl hA hB u' hu' := by
    obtain ⟨ws, rfl⟩ := I.fr.comp_surj ws'
    obtain ⟨u, rfl⟩ := I.fr.w.surjective u'
    exact I.pair (by rw [SemTy.map_ofTyK, RefMap.upd_comp])
      (by rw [SemTy.map_ofTyK, RefMap.upd_comp])
      (hO.pairL hs V A B ws (I.fr.arrows ws harr) hl hA hB u ((I.fr.rel _ _).mpr hu'))
  ext {k} hs V A ws' harr hA {v'} hk := by
    obtain ⟨ws, rfl⟩ := I.fr.comp_surj ws'
    obtain ⟨v, rfl⟩ := I.fr.w.surjective v'
    exact I.extAt (SemTy.map_ofTyK _ _ _ _) (hO.ext hs V A ws (I.fr.arrows ws harr) hA
      ((I.fr.relK k (ws (.free V.focus)) v).mpr hk))
  extD hD hs V A ws' harr hA := by
    obtain ⟨ws, rfl⟩ := I.fr.comp_surj ws'
    obtain ⟨v, hv, H⟩ := hO.extD hD hs V A ws (I.fr.arrows ws harr) hA
    exact ⟨I.fr.w v, (I.fr.rel _ _).mp hv,
      I.extAt (by rw [SemTy.map_ofTyK, RefMap.upd_comp]) H⟩
  extL {k} hs V A ws' harr {q} hl hA u' hu' := by
    obtain ⟨ws, rfl⟩ := I.fr.comp_surj ws'
    obtain ⟨u, rfl⟩ := I.fr.w.surjective u'
    exact I.extAt (by rw [SemTy.map_ofTyK, RefMap.upd_comp])
      (hO.extL hs V A ws (I.fr.arrows ws harr) hl hA u ((I.fr.rel _ _).mpr hu'))

/-! ## Closure -/

theorem fstObj_map (o : M.frame.Obj) : M'.fstObj (I.fr.obj o) = (M.fstObj o).map I.fr.obj :=
  I.stepObj_map (fun _ => o.1) o .fst

theorem sndObj_map (o : M.frame.Obj) : M'.sndObj (I.fr.obj o) = (M.sndObj o).map I.fr.obj :=
  I.stepObj_map (fun _ => o.1) o .snd

theorem atObj_map (o : M.frame.Obj) : M'.atObj (I.fr.obj o) = (M.atObj o).map I.fr.obj :=
  I.stepObj_map (fun _ => o.1) o (.at [])

theorem appObj_map (o : M.frame.Obj) (y : M.frame.W) :
    M'.appObj (I.fr.obj o) (I.fr.w y) = (M.appObj o y).map I.fr.obj :=
  I.stepObj_map (fun _ => y) o (.app [])

theorem diaObj_map (o : M.frame.Obj) (y : M.frame.W) :
    M'.diaObj (I.fr.obj o) (I.fr.w y) = (M.diaObj o y).map I.fr.obj :=
  I.stepObj_map (fun _ => y) o (.dia [])

theorem wrapAt_map (y : M.frame.W) (o : M.frame.Obj) :
    I.fr.obj (o.wrapAt y) = (I.fr.obj o).wrapAt (I.fr.w y) := rfl

/-- The base reading of a value, along the isomorphism. -/
theorem bind_as_map (x : M.frame.W) (r : Option M.frame.Obj) :
    (r.map I.fr.obj).bind (Frame.Obj.as (I.fr.w x) .base) =
      (r.bind (Frame.Obj.as x .base)).map (I.fr.d x) := by
  cases r with
  | none => rfl
  | some o => exact (I.fr.as_base x o).symm

open Classical in
/-- ⭐**A combinator keeps its value along the isomorphism.** -/
theorem _root_.V14.Comb.eval_map : ∀ (P : Comb σ) (ws : WRef → M.frame.W) (o : M.frame.Obj),
    P.eval M' (I.fr.w ∘ ws) (I.fr.obj o) = (P.eval M ws o).map I.fr.obj
  | .id, _, _ => rfl
  | .comp g h, ws, o => by
      simp only [Comb.eval, Comb.eval_map h ws o]
      cases Comb.eval M h ws o with
      | none => rfl
      | some a => exact Comb.eval_map g ws a
  | .fst, _, o => I.fstObj_map o
  | .snd, _, o => I.sndObj_map o
  | .pair g h, ws, o => by
      simp only [Comb.eval, Comb.eval_map g ws o, Comb.eval_map h ws o]
      cases Comb.eval M g ws o with
      | none => rfl
      | some a =>
          cases Comb.eval M h ws o with
          | none => rfl
          | some b => exact (I.fr.pair_map a b).symm
  | .unit, _, _ => rfl
  | .func f gs, ws, o => by
      have key : ∀ i, (Comb.eval M' (gs i) (I.fr.w ∘ ws) (I.fr.obj o)).bind
          (Frame.Obj.as (I.fr.obj o).1 .base) =
            ((Comb.eval M (gs i) ws o).bind (Frame.Obj.as o.1 .base)).map (I.fr.d o.1) :=
        fun i => by rw [Comb.eval_map (gs i) ws o]; exact I.bind_as_map o.1 _
      simp only [Comb.eval]
      change dite _ _ _ = _
      by_cases h : ∀ i, ∃ d, (Comb.eval M (gs i) ws o).bind (Frame.Obj.as o.1 .base) = some d
      · have h' : ∀ i, ∃ d, (Comb.eval M' (gs i) (I.fr.w ∘ ws) (I.fr.obj o)).bind
            (Frame.Obj.as (I.fr.obj o).1 .base) = some d := fun i =>
          ⟨_, by rw [key, (h i).choose_spec, Option.map_some]⟩
        rw [dif_pos h, dif_pos h', Option.map_some]
        have e : (fun i => (h' i).choose) = fun i => I.fr.d o.1 (h i).choose := by
          funext i
          have k := (key i).symm.trans (h' i).choose_spec
          rw [(h i).choose_spec, Option.map_some] at k
          exact (Option.some.inj k).symm
        rw [e]
        exact congrArg some (Sigma.ext rfl (heq_of_eq (Sigma.ext rfl
          (heq_of_eq (I.funcI f o.1 _).symm))))
      · rw [dif_neg h, Option.map_none, dif_neg]
        refine fun h' => h fun i => ?_
        obtain ⟨d', hd'⟩ := h' i
        rw [key] at hd'
        cases hc : (Comb.eval M (gs i) ws o).bind (Frame.Obj.as o.1 .base) with
        | none => rw [hc, Option.map_none] at hd'; cases hd'
        | some d => exact ⟨d, rfl⟩
  | .app u, ws, o => I.appObj_map o (ws u)
  | .atOut _, _, o => I.atObj_map o
  | .atIn _, _, _ => rfl
  | .atRe u, ws, ⟨x, S, d⟩ => by cases S <;> rfl
  | .atJoin, _, ⟨x, S, d⟩ => by
      cases S with
      | «at» _ S => cases S <;> rfl
      | _ => rfl
  | .atMap _ g, ws, o => by
      simp only [Comb.eval, I.atObj_map o]
      cases M.atObj o with
      | none => rfl
      | some a =>
          simp only [Option.map_some, Option.bind_some, Comb.eval_map g ws a]
          cases Comb.eval M g ws a with
          | none => rfl
          | some b => rfl
  | .atPair _, _, o => by
      simp only [Comb.eval, I.fstObj_map o, I.sndObj_map o]
      cases M.fstObj o with
      | none => rfl
      | some a =>
          simp only [Option.map_some, Option.bind_some, I.atObj_map a]
          cases M.atObj a with
          | none => rfl
          | some a' =>
              cases M.sndObj o with
              | none => rfl
              | some b =>
                  simp only [Option.map_some, Option.bind_some, I.atObj_map b]
                  cases M.atObj b with
                  | none => rfl
                  | some b' =>
                      simp only [Option.map_some, Option.bind_some, ← I.fr.pair_map]
                      cases a'.pair b' with
                      | none => rfl
                      | some c => rfl
  | .atUnit _, _, _ => rfl
  | .nuLam c B g, ws, o => by
      simp only [Comb.eval]
      rw [← SemTy.map_ofTyK]
      exact I.nuVal_map fun y => by rw [RefMap.upd_comp]; exact Comb.eval_map g _ o
  | .diaLam _ c B g, ws, o => by
      simp only [Comb.eval]
      rw [← SemTy.map_ofTyK]
      refine I.diaVal_map (fun y => ?_) fun y => ?_
      · rw [I.sndObj_map o]
        cases M.sndObj o with
        | none => rfl
        | some b => simp only [Option.map_some, Option.bind_some, I.diaObj_map b,
            Option.isSome_map]
      · rw [RefMap.upd_comp, I.fstObj_map o, I.sndObj_map o]
        cases M.fstObj o with
        | none => rfl
        | some a =>
            cases M.sndObj o with
            | none => rfl
            | some b =>
                simp only [Option.map_some, Option.bind_some, I.diaObj_map b]
                cases M.diaObj b y with
                | none => rfl
                | some z =>
                    simp only [Option.map_some, Option.bind_some, ← wrapAt_map,
                      ← I.fr.pair_map]
                    cases (a.wrapAt y).pair z with
                    | none => rfl
                    | some p => exact Comb.eval_map g _ p

include I in
/-- ⭐⭐**Closure is kept along an isomorphism.** -/
theorem closed (hM : M.Closed) : M'.Closed := by
  intro P A B L x ws' hP hOk harr
  obtain ⟨ws, rfl⟩ := I.fr.comp_surj ws'
  refine (I.fr.forall_dom (SemTy.map_ofTy I.fr.w ws A).symm (fun o =>
    ∃ e : M'.frame.Dom (I.fr.w (ws x)) (SemTy.ofTy (I.fr.w ∘ ws) B),
      P.eval M' (I.fr.w ∘ ws) o = some ⟨_, _, e⟩)).mpr fun d => ?_
  refine (I.fr.exists_dom (SemTy.map_ofTy I.fr.w ws B).symm (fun o =>
    P.eval M' (I.fr.w ∘ ws) (I.fr.obj ⟨ws x, SemTy.ofTy ws A, d⟩) = some o)).mpr ?_
  obtain ⟨e, he⟩ := hM P A B L x ws hP hOk (I.fr.arrows ws harr) d
  exact ⟨e, by rw [Comb.eval_map, he, Option.map_some]⟩

include I in
/-- ⭐⭐**The models `Entails` ranges over are closed under isomorphism.** -/
theorem good (hM : M.Closed) (hO : M.Laws) : M'.Closed ∧ M'.Laws :=
  ⟨I.closed hM, I.laws hO⟩

end Model.Iso

end V14
