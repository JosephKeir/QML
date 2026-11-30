import QML.QML_v12m_GLimit
import QML.QML_v12m_SubstFaithful

/-!
# QML v12m — 5 on the growing tree: names are unique

Names by origin (`docs/v12-modal-extensions.md` §3 5, (N1)): under 5 every object of a child
has exactly one origin, so the cluster model can share its modal carriers with `keep` the
identity.  This file proves the invariant behind it: along every edge, a child's address is
named by at most one committed kept parent item.

Naming is by an address (`.inl z`) or by its η-term (`.inr η z`).  η-expansion is injective
exactly at the types with a base or a possible part (`VarType.etaInj`); at the others (built from
`𝟙`, `×` and `□`) every world has one object, so names need not be unique there; nor does a
substitution ever read them (`Term.subst_congrF`).

* `NamesE`, `KeepInj`, `GNetSt.NamesInj`;
* `eta_inj` (at `VarType.etaInj`, in `SubstFaithful`), `gPath_keep_inj'`, `names_ref`.

Under T a lifted root `m : □A` has kept items besides `m.keep`: those of `m.here`.  They are its
residual, which lands under the child's fresh variable, so no other entry names them
(`lift_item_cases`, `keepInj_gliftG`).
-/

namespace V12M

-- The growing tree is built in the `◇⁰`-free language: `NoOpt` is a scope assumption, asked of
-- every declaration (4 with `Opt` reads it in 4c, docs §12.53)
set_option linter.unusedSectionVars false

variable [ModalSys] [ModalSys.NoOpt]

namespace GArrow

open BArrow

variable {σ : Signature}

/-- An entry **names** `z`: it is `z`, or `z`'s η-term. -/
def NamesE (e : LEnt σ) (z : VarSymb) : Prop :=
  e = .inl z ∨ ∃ (L : List Entry) (T : VarType) (hz : (ctxOfE L).ref z = some T),
    e = .inr ⟨L, T, _, Term.eta z T hz⟩

/-- An edge names a child address, at an η-faithful type, by at most one committed kept parent
    item. -/
def KeepInj (cl : List Entry) (k : Option VarSymb) (f : VarSymb → LEnt σ) : Prop :=
  ∀ v v' U U' z, (ctxOfE cl).kView k (.step v .keep) = some U →
    (ctxOfE cl).kView k (.step v' .keep) = some U' → U.etaInj = true → U'.etaInj = true →
    NamesE (f (.step v .keep)) z → NamesE (f (.step v' .keep)) z → v = v'

/-- ⭐**Names are unique** along every edge of a network. -/
def GNetSt.NamesInj (N : GNetSt σ) : Prop :=
  ∀ c p, N.Live (c :: p) → KeepInj (N.fcl (c :: p)) (N.kind (c :: p)) (N.fmap (c :: p))

/-! ## Injectivity of the naming maps -/

theorem VarSymb.inner_inj {w w' : VarSymb} (h : w.inner = w'.inner) : w = w' := by
  cases hk : ModalSys.keepOnly
  · rw [VarSymb.inner_box hk, VarSymb.inner_box hk] at h
    exact (VarSymb.step.inj h).1
  · rw [VarSymb.inner_keepOnly hk, VarSymb.inner_keepOnly hk] at h
    exact (VarSymb.step.inj (VarSymb.step.inj h).1).1

theorem sig_pair_inj {Γ : Ctx} {A B : VarType} {a a' : Ann A} {b b' : Ann B}
    {s : Term σ Γ A a} {s' : Term σ Γ A a'} {t : Term σ Γ B b} {t' : Term σ Γ B b'}
    (h : (⟨_, Term.pair s t⟩ : Σ c, Term σ Γ (.VTypeProd A B) c) = ⟨_, Term.pair s' t'⟩) :
    (⟨_, s⟩ : Σ c, Term σ Γ A c) = ⟨_, s'⟩ ∧ (⟨_, t⟩ : Σ c, Term σ Γ B c) = ⟨_, t'⟩ := by
  cases h
  exact ⟨rfl, rfl⟩

theorem sig_boxtm_inj {Γ : Ctx} {A : VarType} {a a' : Ann A}
    {s : Term σ Γ.boxIn A a} {s' : Term σ Γ.boxIn A a'}
    (h : (⟨_, Term.boxtm s⟩ : Σ c, Term σ Γ (.VTypeBox A) c) = ⟨_, Term.boxtm s'⟩) :
    (⟨_, s⟩ : Σ c, Term σ Γ.boxIn A c) = ⟨_, s'⟩ := by
  cases h
  rfl

/-- ⭐η-expansion is injective at an η-faithful type. -/
theorem eta_inj :
    ∀ {Γ : Ctx} (T : VarType), T.etaInj = true → ∀ {w w' : VarSymb}
      (h : Γ.ref w = some T) (h' : Γ.ref w' = some T),
      (⟨_, Term.eta (σ := σ) w T h⟩ : Σ a, Term σ Γ T a) = ⟨_, Term.eta w' T h'⟩ → w = w'
  | _, .Var, _, _, _, _, _, e => by
      have := eq_of_heq (Sigma.mk.inj e).2
      injection this
  | _, .VTypeOne, hT, _, _, _, _, _ => by cases hT
  | Γ, .VTypeProd A B, hT, w, w', h, h', e => by
      have e' : (⟨_, Term.pair (Term.eta (σ := σ) (.step w .fst) A (Ctx.ref_fst_of h))
            (Term.eta (.step w .snd) B (Ctx.ref_snd_of h))⟩ : Σ c, Term σ Γ (.VTypeProd A B) c) =
          ⟨_, Term.pair (Term.eta (.step w' .fst) A (Ctx.ref_fst_of h'))
            (Term.eta (.step w' .snd) B (Ctx.ref_snd_of h'))⟩ := e
      obtain ⟨e₁, e₂⟩ := sig_pair_inj e'
      simp only [VarType.etaInj, Bool.or_eq_true] at hT
      rcases hT with hA | hB
      · exact (VarSymb.step.inj (eta_inj A hA _ _ e₁)).1
      · exact (VarSymb.step.inj (eta_inj B hB _ _ e₂)).1
  | Γ, .VTypeBox A, hT, w, w', h, h', e => by
      have e' : (⟨_, Term.boxtm (Term.eta (σ := σ) w.inner A (Ctx.ref_inner h))⟩ :
          Σ c, Term σ Γ (.VTypeBox A) c) =
          ⟨_, Term.boxtm (Term.eta w'.inner A (Ctx.ref_inner h'))⟩ := e
      exact VarSymb.inner_inj (eta_inj A hT _ _ (sig_boxtm_inj e'))
  | _, .VTypeDia A, _, w, w', h, h', e => by
      have := (Sigma.mk.inj e).1
      injection this

/-- With T off, a keepable type has no projections. -/
theorem step_proj_keepable (hT : ModalSys.T = false) {U : VarType} (hU : U.keepable = true)
    {s : Step} (hs : s.isProj = true) : U.step s = none := by
  cases U <;> cases s <;> simp_all [VarType.step, VarType.keepable, Step.isProj]

theorem walk_cons_some {U A : VarType} {s : Step} {q : List Step}
    (h : U.walk (s :: q) = some A) : ∃ U₁, U.step s = some U₁ ∧ U₁.walk q = some A := by
  simp only [VarType.walk] at h
  cases h₁ : U.step s with
  | none => rw [h₁] at h; cases h
  | some U₁ => rw [h₁] at h; exact ⟨U₁, rfl, h⟩

/-- ⭐**Kept items' paths are told apart by `gPath`** (T off): two projection paths to keepable
    types with one kept image are one path. -/
theorem gPath_keep_inj_noT (hT : ModalSys.T = false) :
    ∀ (U : VarType) (p p' : List Step), PPath p → PPath p' → ∀ {A A' : VarType},
      U.walk p = some A → U.walk p' = some A' → A.keepable = true → A'.keepable = true →
      gPath U p .keep = gPath U p' .keep → p = p'
  | _, [], [], _, _, _, _, _, _, _, _, _ => rfl
  | U, [], s :: q, _, hp', A, A', hw, hw', hA, _, _ => by
      obtain rfl : U = A := Option.some.inj hw
      obtain ⟨U₁, h₁, -⟩ := walk_cons_some hw'
      rw [step_proj_keepable hT hA (Step.isProj_of_isStruct (hp' s List.mem_cons_self))] at h₁
      cases h₁
  | U, s :: q, [], hp, _, A, A', hw, hw', _, hA', _ => by
      obtain rfl : U = A' := Option.some.inj hw'
      obtain ⟨U₁, h₁, -⟩ := walk_cons_some hw
      rw [step_proj_keepable hT hA' (Step.isProj_of_isStruct (hp s List.mem_cons_self))] at h₁
      cases h₁
  | U, s :: q, s' :: q', hp, hp', A, A', hw, hw', hA, hA', e => by
      obtain ⟨U₁, h₁, hq⟩ := walk_cons_some hw
      obtain ⟨U₂, h₂, hq'⟩ := walk_cons_some hw'
      have hpq : PPath q := fun x hx => hp x (List.mem_cons_of_mem _ hx)
      have hpq' : PPath q' := fun x hx => hp' x (List.mem_cons_of_mem _ hx)
      cases U with
      | VTypeProd B C =>
          cases s <;> cases s' <;> simp only [VarType.step] at h₁ h₂
          all_goals first
            | (cases h₁; done)
            | (cases h₂; done)
            | (cases h₁; cases h₂; simp only [gPath, List.cons.injEq] at e
               first
                 | exact absurd e.1 (by decide)
                 | rw [gPath_keep_inj_noT hT _ q q' hpq hpq' hq hq' hA hA' e.2])
      | VTypeBox B =>
          cases s <;> simp only [VarType.step] at h₁
          all_goals first
            | (cases h₁; done)
            | (simp [hT] at h₁; done)
            | exact absurd (hp _ List.mem_cons_self) (by decide)
      | VTypeDia B =>
          cases s <;> simp only [VarType.step] at h₁
          all_goals first
            | (cases h₁; done)
            | exact absurd (hp _ List.mem_cons_self) (by decide)
      | Var => cases s <;> simp [VarType.step] at h₁
      | VTypeOne => cases s <;> simp [VarType.step] at h₁

/-- ⭐**Kept items' paths are told apart by `gPath`**, with T on or off. -/
theorem gPath_keep_inj' (hF : ModalSys.Four = true) (U : VarType) (p p' : List Step)
    (hp : PPath p) (hp' : PPath p') {A A' : VarType} (hw : U.walk p = some A)
    (hw' : U.walk p' = some A') (hA : A.keepable = true) (hA' : A'.keepable = true)
    (e : gPath U p .keep = gPath U p' .keep) : p = p' := by
  cases hT : ModalSys.T
  · exact gPath_keep_inj_noT hT U p p' hp hp' hw hw' hA hA' e
  · have hko : ModalSys.keepOnly = true := by simp [ModalSys.keepOnly, hT, hF]
    exact (gPath_keep_inj hT hko U p p' [] [] hp hp' hw hw' hA hA'
      (by simpa using e)).1

/-- What an entry names, it declares, at the entry's type. -/
theorem names_ref {Δ : Ctx} {e : LEnt σ} {U : VarType} (he : (entOf Δ e).OkRef U) {z : VarSymb}
    (hn : NamesE e z) : Δ.ref z = some U := by
  rcases hn with rfl | ⟨L, T, hz, rfl⟩
  · exact he
  · have hL : (ctxOfE L).Le Δ := by
      by_contra hn
      rw [show entOf Δ (.inr ⟨L, T, _, Term.eta z T hz⟩) = .hide from dif_neg hn] at he
      exact he
    rw [show entOf Δ (.inr ⟨L, T, _, Term.eta z T hz⟩) = .tm (Term.mono hL (Term.eta z T hz))
      from dif_pos hL] at he
    cases he
    exact hL.ref hz

theorem namesE_inl {w z : VarSymb} : NamesE (σ := σ) (.inl w) z ↔ w = z := by
  constructor
  · rintro (h | ⟨_, _, _, h⟩)
    · exact Sum.inl.inj h
    · cases h
  · rintro rfl
    exact Or.inl rfl

omit [ModalSys] in
theorem root_ext_inj {r r' : Root} {g g' : List Step}
    (h : (VarSymb.root r).ext g = (VarSymb.root r').ext g') : r = r' ∧ g = g' := by
  have h₁ := congrArg VarSymb.rt h
  have h₂ := congrArg VarSymb.path h
  rw [VarSymb.ext_rt, VarSymb.ext_rt] at h₁
  rw [VarSymb.ext_path, VarSymb.ext_path] at h₂
  exact ⟨h₁, by simpa [VarSymb.path] using h₂⟩

/-- A kept item's address: a declared root and a projection path walking to its keepable type. -/
theorem keep_item_root {l : List Entry} {u : VarSymb} {U : VarType}
    (h : (ctxOfE l).boxIn (.step u .keep) = some U) :
    ∃ r, u = (VarSymb.root (.free r)).ext u.path ∧ PPath u.path ∧
      ((ctxOfE l).rootTy r).walk u.path = some U ∧ U.keepable = true := by
  obtain ⟨-, hu, hk⟩ := Ctx.boxIn_keep h
  obtain ⟨hpp, -⟩ := reach_ppathC inferInstance hu
  obtain ⟨r, hr, -, hroot⟩ := ref_rtE hu
  have he : u = (VarSymb.root (.free r)).ext u.path := by
    rw [← hr]
    exact VarSymb.eq_root_ext u
  refine ⟨r, he, hpp, ?_, hk⟩
  have := Ctx.ref_ext_ppath (ctxOfE l) u.path (.root u.rt) hpp
  rw [← VarSymb.eq_root_ext u, hu, hroot] at this
  simpa using this.symm

/-- ⭐**A child's naming map is injective on kept items**: `gImg` keeps the root and moves the path
    by `gPath`. -/
theorem keepInj_gchild (hF : ModalSys.Four = true) (l : List Entry) (kd : Option VarSymb) :
    KeepInj l kd (ofRen (σ := σ) (gchildMap l kd)) := by
  intro v v' U U' z hv hv' _ _ hn hn'
  have hb := kView_boxIn' hv (by rintro ⟨_, _, _, h⟩; cases h)
  have hb' := kView_boxIn' hv' (by rintro ⟨_, _, _, h⟩; cases h)
  rw [ofRen, namesE_inl] at hn hn'
  have hg : ∀ u : VarSymb, gchildMap l kd (.step u .keep) = gImg (ctxOfE l) id (.step u .keep) := by
    intro u
    cases kd with
    | none => rfl
    | some x =>
        change (if VarSymb.step u .keep = .step x .dia then _ else _) = _
        rw [if_neg (by simp)]
  rw [hg] at hn hn'
  obtain ⟨r, hr, hp, hw, hk⟩ := keep_item_root hb
  obtain ⟨r', hr', hp', hw', hk'⟩ := keep_item_root hb'
  have e := hn.trans hn'.symm
  rw [hr, hr'] at e
  simp only [gImg, VarSymb.ext_rt, VarSymb.rt, VarSymb.ext_path, VarSymb.path,
    List.nil_append, id] at e
  obtain ⟨er, eg⟩ := root_ext_inj e
  cases er
  rw [hr, hr', gPath_keep_inj' hF _ _ _ hp hp' hw hw' hk hk' eg]

namespace GNetSt

variable {N : GNetSt σ}

theorem NamesInj.setSt (hI : N.NamesInj) (s : Node) (t : GNodeSt σ) : (N.setSt s t).NamesInj :=
  fun c p hk => hI c p ((live_setSt N s t _).mp hk)

theorem NamesInj.setFwd (hI : N.NamesInj) {k : Node} {cl : List Entry}
    {f : VarSymb → LEnt σ} {fw : VarSymb → ℕ} (hk : KeepInj cl (N.kind k) f) :
    (N.setFwd k cl f fw).NamesInj := by
  intro c p hl
  rw [live_setFwd] at hl
  by_cases he : (c :: p : Node) = k
  · subst he
    simp only [GNetSt.setFwd, Function.update_self]
    exact hk
  · simp only [GNetSt.setFwd, Function.update_of_ne he]
    exact hI c p hl

/-- The root's self-edge is not a child's. -/
theorem NamesInj.setLoop (hI : N.NamesInj) {cl : List Entry} {f : VarSymb → LEnt σ}
    {fw : VarSymb → ℕ} : (N.setFwd [] cl f fw).NamesInj := by
  intro c p hl
  rw [live_setFwd] at hl
  simp only [GNetSt.setFwd, Function.update_of_ne (List.cons_ne_nil c p)]
  exact hI c p hl

theorem NamesInj.henk (hI : N.NamesInj) (s : Node)
    (o : Σ l : List Entry, WFF σ (ctxOfE l) 0) : (N.henk s o).NamesInj := by
  obtain ⟨l, φ⟩ := o
  simp only [GNetSt.henk]
  split_ifs
  · split
    · split_ifs
      · exact hI.setSt _ _
      · exact hI
    · split_ifs
      · exact hI.setSt _ _
      · exact hI
    · exact hI
  · exact hI

theorem NamesInj.henkSrc (hI : N.NamesInj) (s : Node)
    (o : Σ l : List Entry, WFF σ (ctxOfE l) 0) : (N.henkSrc s o).NamesInj :=
  fun c p hk => hI c p ((live_of_nch (N := N) (N' := N.henkSrc s o) rfl (c :: p)).mp hk)

theorem NamesInj.newChild (hI : N.NamesInj) {s : Node} (hs : N.Live s) (kd : Option VarSymb)
    (t : GNodeSt σ) {f : VarSymb → LEnt σ} (fw : VarSymb → ℕ) (hk : KeepInj (N.st s).l kd f) :
    (N.newChild s kd t f fw).NamesInj := by
  have hks : (N.nch s :: s : Node) ≠ s := NetSt.ne_parent _ s
  intro c p hl
  rcases (live_newChild hs kd t f fw _).mp hl with hl | he
  · have hne : (c :: p : Node) ≠ N.nch s :: s := fun h => not_live_new s (h ▸ hl)
    change KeepInj (Function.update N.fcl _ (N.st s).l (c :: p))
      (Function.update N.kind _ kd (c :: p)) (Function.update N.fmap _ f (c :: p))
    simp only [Function.update_of_ne hne]
    exact hI c p hl
  · rw [he]
    change KeepInj (Function.update N.fcl _ (N.st s).l _) (Function.update N.kind _ kd _)
      (Function.update N.fmap _ f _)
    simp only [Function.update_self]
    exact hk

theorem NamesInj.mkChild (hF : ModalSys.Four = true) (hI : N.NamesInj) {s : Node} (hs : N.Live s)
    (o : Σ l : List Entry, WFF σ (ctxOfE l) 0) : (N.mkChild hF s o).NamesInj := by
  obtain ⟨l, φ⟩ := o
  simp only [GNetSt.mkChild]
  split_ifs
  · split
    · split_ifs
      · exact hI
      · exact hI.newChild hs _ _ _ (keepInj_gchild hF _ _)
    · split_ifs
      · split
        · exact hI.newChild hs _ _ _ (keepInj_gchild hF _ _)
        · exact hI
      · exact hI
    · exact hI
  · exact hI

end GNetSt

/-- ⭐**Realising forward keeps names unique**: the new variable's kept items go to distinct
    addresses under the child's fresh variable, which no older entry names. -/
theorem keepInj_gextF (hF : ModalSys.Four = true) {cl : List Entry} {k : Option VarSymb}
    {f : VarSymb → LEnt σ} {tl : List Entry} (hkd : KOld k cl.length)
    (hf : EntOk ((ctxOfE cl).kView k) (ctxOfE tl) f) (hold : KeepInj cl k f) (A : VarType) :
    KeepInj (.decl A :: cl) k (gextF f A cl.length tl.length) := by
  intro v v' U U' z hv hv' hU hU' hn hn'
  have fresh : ∀ {w : VarSymb} {W : VarType} {g : List Step},
      (ctxOfE cl).kView k (.step w .keep) = some W → w.rt ≠ .free cl.length →
      NamesE (f (.step w .keep)) ((VarSymb.root (.free tl.length)).ext g) → False := by
    intro w W g hw _ hnw
    obtain ⟨r, hr, hlt, -⟩ := ref_rtE (names_ref (hf _ _ rfl hw) hnw)
    rw [VarSymb.ext_rt] at hr
    cases hr
    omega
  by_cases h₁ : v.rt = .free cl.length <;> by_cases h₂ : v'.rt = .free cl.length
  · rw [gextF_new h₁, namesE_inl] at hn
    rw [gextF_new h₂, namesE_inl] at hn'
    obtain ⟨r, hr, hp, hw, hk⟩ := keep_item_root (kView_boxIn hkd h₁ hv)
    obtain ⟨r', hr', hp', hw', hk'⟩ := keep_item_root (kView_boxIn hkd h₂ hv')
    have hrr : r = cl.length := by
      have := congrArg VarSymb.rt hr
      rw [VarSymb.ext_rt, h₁] at this
      exact (Root.free.inj this).symm
    have hrr' : r' = cl.length := by
      have := congrArg VarSymb.rt hr'
      rw [VarSymb.ext_rt, h₂] at this
      exact (Root.free.inj this).symm
    subst hrr hrr'
    rw [rootTyE_new] at hw hw'
    obtain ⟨-, eg⟩ := root_ext_inj (hn.trans hn'.symm)
    rw [hr, hr', gPath_keep_inj' hF A _ _ hp hp' hw hw' hk hk' eg]
  · rw [gextF_new h₁, namesE_inl] at hn
    rw [gextF_old h₂] at hn'
    rw [kView_oldE h₂] at hv'
    exact (fresh hv' h₂ (hn ▸ hn')).elim
  · rw [gextF_old h₁] at hn
    rw [gextF_new h₂, namesE_inl] at hn'
    rw [kView_oldE h₁] at hv
    exact (fresh hv h₁ (hn' ▸ hn)).elim
  · rw [gextF_old h₁] at hn
    rw [gextF_old h₂] at hn'
    rw [kView_oldE h₁] at hv
    rw [kView_oldE h₂] at hv'
    exact hold v v' U U' z hv hv' hU hU' hn hn'

/-- A committed witness root adds no kept item. -/
theorem keepInj_wit {cl : List Entry} {k : Option VarSymb} {f : VarSymb → LEnt σ} {X : VarType}
    (hkk : KindOk k) (hold : KeepInj cl k f) : KeepInj (.wit X :: cl) k f :=
  fun v v' U U' z hv hv' => hold v v' U U' z
    ((Ctx.kView_addWit_ty (ctxOfE_fresh le_rfl) X k hkk _).symm.trans hv)
    ((Ctx.kView_addWit_ty (ctxOfE_fresh le_rfl) X k hkk _).symm.trans hv')

/-- ⭐Committing the next entry keeps names unique. -/
theorem keepInj_grealMap (hF : ModalSys.Four = true) {ts tt : GNodeSt σ} {cl : List Entry}
    {k : Option VarSymb} {f : VarSymb → LEnt σ} (hkd : KDecl (ctxOfE cl) k)
    (hf : EntOk ((ctxOfE cl).kView k) (ctxOfE tt.l) f) (hold : KeepInj cl k f) :
    KeepInj (nextE ts.l cl :: cl) k (GNetSt.grealMap ts tt cl f) := by
  cases he : nextE ts.l cl with
  | decl A => rw [GNetSt.grealMap_decl he]; exact keepInj_gextF hF (kOld_of_kDeclE hkd) hf hold A
  | wit X => rw [GNetSt.grealMap_wit he]; exact keepInj_wit hkd.kind hold

namespace GNetSt

variable {N : GNetSt σ}

theorem NamesInj.realF (hF : ModalSys.Four = true) (hN : N.Good)
    (hI : N.NamesInj) {k : Node} (hk : N.Live k) : (N.realF hF k).NamesInj := by
  match k with
  | [] =>
      simp only [GNetSt.realF]
      split_ifs
      · exact (hI.setSt _ _).setLoop
      · exact hI
      · exact (hI.setSt _ _).setLoop
      · exact hI
  | c :: p =>
      simp only [GNetSt.realF]
      split_ifs
      · obtain ⟨_, hkd, hf, _⟩ := hN.fwd c p hk
        exact (hI.setSt _ _).setFwd (keepInj_grealMap hF hkd hf (hI c p hk))
      · exact hI

theorem NamesInj.iterate_realF (hF : ModalSys.Four = true) (k : Node) :
    ∀ (j : ℕ) {N : GNetSt σ}, N.Good → N.Live k → N.NamesInj →
      ((fun N' => N'.realF hF k)^[j] N).NamesInj
  | 0, _, _, _, hI => hI
  | j + 1, _, hN, hk, hI => by
      rw [Function.iterate_succ_apply]
      exact NamesInj.iterate_realF hF k j (hN.realF hF hk)
        ((live_of_nch (nch_realF hF _ k) k).mpr hk) (hI.realF hF hN hk)

theorem NamesInj.catchUp (hF : ModalSys.Four = true) (hN : N.Good)
    (hI : N.NamesInj) {k : Node} (hk : N.Live k) : (N.catchUp hF k).NamesInj := by
  match k with
  | [] =>
      simp only [GNetSt.catchUp]
      split_ifs
      · exact NamesInj.iterate_realF hF [] _ hN hk hI
      · exact hI
  | c :: p => exact NamesInj.iterate_realF hF (c :: p) _ hN hk hI

end GNetSt

/-- A lift's new kept items: the root itself and, under T, those of its `here` value. -/
theorem lift_item_cases {cl : List Entry} {k : Option VarSymb} {T : VarType}
    (hkd : KOld k cl.length) (hl : T.liftable = true) {v : VarSymb} {U : VarType}
    (h₁ : v.rt = .free cl.length) (hv : (ctxOfE (.decl T :: cl)).kView k (.step v .keep) = some U) :
    (v = .root (.free cl.length) ∧ U = T) ∨ ∃ A q, T = .VTypeBox A ∧ v.path = .here :: q ∧
      PPath q ∧ A.walk q = some U ∧ U.keepable = true := by
  obtain ⟨r, hr, hp, hw, hk⟩ := keep_item_root (kView_boxIn hkd h₁ hv)
  have hrr : r = cl.length := by
    have := congrArg VarSymb.rt hr
    rw [VarSymb.ext_rt, h₁] at this
    exact (Root.free.inj this).symm
  subst hrr
  rw [rootTyE_new] at hw
  cases hpath : v.path with
  | nil =>
      rw [hpath] at hr hw
      exact .inl ⟨hr, (Option.some.inj hw).symm⟩
  | cons s q =>
      rw [hpath] at hw hp
      obtain ⟨U₁, h₁', hq⟩ := walk_cons_some hw
      have hpq : PPath q := fun x hx => hp x (List.mem_cons_of_mem _ hx)
      have hs := hp s List.mem_cons_self
      cases T with
      | VTypeBox A =>
          cases s with
          | here =>
              obtain ⟨-, rfl⟩ := VarType.step_here h₁'
              exact .inr ⟨_, q, rfl, rfl, hpq, hq, hk⟩
          | fst | snd => cases h₁'
          | box | dia | keep | «at» => exact absurd hs (by decide)
          | up _ _ => cases hs
      | VTypeDia Z =>
          cases s with
          | fst | snd | here => cases h₁'
          | box | dia | keep | «at» => exact absurd hs (by decide)
          | up _ _ => cases hs
      | Var | VTypeOne | VTypeProd _ _ => simp [VarType.liftable] at hl

/-- A residual kept item of a lifted root lands under the fresh variable. -/
theorem gliftG_res_here {f : VarSymb → LEnt σ} {T : VarType} {c : ℕ} {κ : LEnt σ} {ρ : Root}
    {A : VarType} {v : VarSymb} {q : List Step} (hA : T = .VTypeBox A) (hq : v.path = .here :: q)
    (h₁ : v.rt = .free c) :
    gliftG f T c κ ρ (.step v .keep) = .inl ((VarSymb.root ρ).ext (gPath A q .keep)) := by
  have hnk : ¬ (v = .root (.free c) ∧ Step.keep = .keep) := fun h => by
    rw [h.1] at hq
    cases hq
  rw [gliftG_res h₁ hnk, hA, hq]
  rfl

/-- ⭐**A guarded lift keeps names unique**: the new root's kept item names only the lifted address,
    which no committed item named; the residual's go to distinct addresses under the child's fresh
    variable, which nothing older names. -/
theorem keepInj_gliftG (hF : ModalSys.Four = true) {cl tl : List Entry} {k : Option VarSymb}
    {f : VarSymb → LEnt σ} (hold : KeepInj cl k f) (hkd : KOld k cl.length)
    (hf : EntOk ((ctxOfE cl).kView k) (ctxOfE tl) f) {T : VarType} (hl : T.liftable = true)
    {z : VarSymb} (hz : (ctxOfE tl).ref z = some T)
    (hfresh : ¬ ∃ v U, (ctxOfE cl).kView k (.step v .keep) = some U ∧
      NamesE (f (.step v .keep)) z) :
    KeepInj (.decl T :: cl) k (gliftG f T cl.length (.inr ⟨tl, T, _, Term.eta (σ := σ) z T hz⟩)
      (.free tl.length)) := by
  have hκ : ∀ w, NamesE (σ := σ) (.inr ⟨tl, T, _, Term.eta z T hz⟩) w → T.etaInj = true →
      w = z := by
    rintro w (he | ⟨L', T', hw, he⟩) hTe
    · cases he
    · have h1 := Sigma.mk.inj (Sum.inr.inj he)
      obtain ⟨rfl, h2⟩ := h1
      obtain ⟨rfl, h4⟩ := Sigma.mk.inj (eq_of_heq h2)
      exact (eta_inj T hTe hz hw (eq_of_heq h4)).symm
  have hzf : ∀ g, z ≠ (VarSymb.root (.free tl.length)).ext g := by
    intro g e
    obtain ⟨r, hr, hlt, -⟩ := ref_rtE hz
    rw [e, VarSymb.ext_rt] at hr
    cases hr
    omega
  have fresh : ∀ {w : VarSymb} {W : VarType} {g : List Step},
      (ctxOfE cl).kView k (.step w .keep) = some W →
      NamesE (f (.step w .keep)) ((VarSymb.root (.free tl.length)).ext g) → False := by
    intro w W g hw hnw
    obtain ⟨r, hr, hlt, -⟩ := ref_rtE (names_ref (hf _ _ rfl hw) hnw)
    rw [VarSymb.ext_rt] at hr
    cases hr
    omega
  intro v v' U U' w hv hv' hU hU' hn hn'
  by_cases h₁ : v.rt = .free cl.length <;> by_cases h₂ : v'.rt = .free cl.length
  · rcases lift_item_cases hkd hl h₁ hv with ⟨e₁, eU⟩ | ⟨A, q, hA, hq, hpq, hw₁, hk₁⟩ <;>
      rcases lift_item_cases hkd hl h₂ hv' with ⟨e₂, eU'⟩ | ⟨A', q', hA', hq', hpq', hw₂, hk₂⟩
    · rw [e₁, e₂]
    · subst e₁ eU
      rw [gliftG_keep] at hn
      rw [gliftG_res_here hA' hq' h₂, namesE_inl] at hn'
      exact (hzf _ ((hκ w hn hU).symm.trans hn'.symm)).elim
    · subst e₂ eU'
      rw [gliftG_keep] at hn'
      rw [gliftG_res_here hA hq h₁, namesE_inl] at hn
      exact (hzf _ ((hκ w hn' hU').symm.trans hn.symm)).elim
    · obtain rfl : A = A' := VarType.VTypeBox.inj (hA.symm.trans hA')
      rw [gliftG_res_here hA hq h₁, namesE_inl] at hn
      rw [gliftG_res_here hA' hq' h₂, namesE_inl] at hn'
      obtain ⟨-, eg⟩ := root_ext_inj (hn.trans hn'.symm)
      have e := gPath_keep_inj' hF A q q' hpq hpq' hw₁ hw₂ hk₁ hk₂ eg
      rw [VarSymb.eq_root_ext v, VarSymb.eq_root_ext v', h₁, h₂, hq, hq', e]
  · rw [gliftG_old h₂] at hn'
    rw [kView_oldE h₂] at hv'
    rcases lift_item_cases hkd hl h₁ hv with ⟨rfl, rfl⟩ | ⟨A, q, hA, hq, -, -, -⟩
    · rw [gliftG_keep] at hn
      obtain rfl := hκ w hn hU
      exact (hfresh ⟨v', U', hv', hn'⟩).elim
    · rw [gliftG_res_here hA hq h₁, namesE_inl] at hn
      subst hn
      exact (fresh hv' hn').elim
  · rw [gliftG_old h₁] at hn
    rw [kView_oldE h₁] at hv
    rcases lift_item_cases hkd hl h₂ hv' with ⟨rfl, rfl⟩ | ⟨A, q, hA, hq, -, -, -⟩
    · rw [gliftG_keep] at hn'
      obtain rfl := hκ w hn' hU'
      exact (hfresh ⟨v, U, hv, hn⟩).elim
    · rw [gliftG_res_here hA hq h₂, namesE_inl] at hn'
      subst hn'
      exact (fresh hv hn).elim
  · rw [gliftG_old h₁] at hn
    rw [gliftG_old h₂] at hn'
    rw [kView_oldE h₁] at hv
    rw [kView_oldE h₂] at hv'
    exact hold v v' U U' w hv hv' hU hU' hn hn'

namespace GNetSt

variable {N : GNetSt σ}

theorem NamesInj.lift
    (hV : ModalSys.Five = true) (hF : ModalSys.Four = true) (hN : N.Good)
    (hI : N.NamesInj) {k : Node} (hk : N.Live k) (o : LTerm σ) : (N.lift hF k o).NamesInj := by
  match k, o with
  | [], ⟨l, T, a, t⟩ =>
      rw [GNetSt.lift_eq]
      simp only [GNetSt.liftE]
      split_ifs
      · intro c p hl
        rw [live_setFwd, live_setSt, live_withSrc] at hl
        simp only [GNetSt.setFwd, Function.update_of_ne (List.cons_ne_nil c p)]
        exact hI c p hl
      all_goals exact hI
  | c :: p, ⟨l, T, a, t⟩ =>
      rw [GNetSt.lift_eq]
      simp only [GNetSt.liftE]
      split_ifs with hcl h hl hv
      · obtain ⟨z, T', hz, he, hnk⟩ := hv.2 hV
        obtain ⟨-, h2⟩ := Sigma.mk.inj he
        obtain ⟨rfl, h3⟩ := Sigma.mk.inj (eq_of_heq h2)
        obtain ⟨rfl, h4⟩ := Sigma.mk.inj (eq_of_heq h3)
        have hz' : (ctxOfE l).ref z = some T := hz
        have ht : t = Term.eta z T hz' := eq_of_heq h4
        clear h4 h3 h2 he hz
        subst ht
        obtain ⟨_, hkd, hf, _⟩ := hN.fwd c p hk
        rw [hcl] at hkd hf
        have hold := hI c p hk
        rw [hcl] at hold
        refine ((hI.setSt _ _).setSt _ _).setFwd ?_
        change KeepInj (.decl T :: (N.st p).l) (N.kind (c :: p)) (gliftG (N.fmap (c :: p)) T
          (N.st p).l.length (.inr ⟨(N.st (c :: p)).l, T, _,
            Term.mono (ctxOfE_le_of_suffix h) (Term.eta z T hz')⟩)
          (.free (N.st (c :: p)).l.length))
        rw [Term.mono_eta]
        refine keepInj_gliftG hF hold (kOld_of_kDeclE hkd) hf hl _ ?_
        rintro ⟨v, U, hv', hn⟩
        exact hnk ⟨v, U, hcl ▸ hv', hn⟩
      all_goals exact hI

end GNetSt

namespace GNetSt

variable {N : GNetSt σ}

theorem NamesInj.applyOp
    (hV : ModalSys.Five = true) (hF : ModalSys.Four = true) (hN : N.Good)
    (hI : N.NamesInj) (o : GOp σ) :
    (N.applyOp hF o).NamesInj := by
  rcases o with ⟨s, o⟩ | ⟨s, o⟩ | k | ⟨k, n⟩
  · simp only [GNetSt.applyOp]
    split_ifs
    · exact (hI.henk s o).henkSrc s o
    · exact hI
  · simp only [GNetSt.applyOp]
    split_ifs with hs
    · exact hI.mkChild hF hs o
    · exact hI
  · simp only [GNetSt.applyOp]
    split_ifs with hk
    · exact hI.realF hF hN hk
    · exact hI
  · simp only [GNetSt.applyOp]
    split_ifs with hk
    · obtain ⟨hN', hk', -⟩ := hN.catchUp hF hk
      exact (hI.catchUp hF hN hk).lift hV hF hN' hk' n
    · exact hI

theorem namesInj_init {l₀ : List Entry} (M₀ : Set (WFF σ (ctxOfE l₀) 0)) :
    (init M₀).NamesInj := fun _ _ hk => nomatch init_live hk

end GNetSt

/-- ⭐**Names are unique along every edge of every network of the chain** (under 5). -/
theorem namesInj_gnet
    [Countable σ.FuncSyms] [Countable σ.RelSyms] (hV : ModalSys.Five = true)
    (hF : ModalSys.Four = true) {l₀ : List Entry}
    {M₀ : Set (WFF σ (ctxOfE l₀) 0)} (hM₀ : Theory.IsMCS M₀) : ∀ n, (gnet hF M₀ n).NamesInj
  | 0 => GNetSt.namesInj_init M₀
  | n + 1 =>
      (namesInj_gnet hV hF hM₀ n).applyOp hV hF (good_gnet hF hM₀ n) (gsched n)

variable [Countable σ.FuncSyms] [Countable σ.RelSyms]
  {hF : ModalSys.Four = true} {l₀ : List Entry} {M₀ : Set (WFF σ (ctxOfE l₀) 0)}

/-- ⭐**Names are unique in the limit** (`docs/v12-modal-extensions.md` §3 5, (N1)): two kept
    items of a parent that name one address of the child, at an η-faithful type, are one item. -/
theorem names_unique (hV : ModalSys.Five = true)
    (hM₀ : Theory.IsMCS M₀) {s t : GW hF M₀} (h : GCh hF M₀ s t) {i i' : ℕ} {v v' z : VarSymb}
    {U U' : VarType} (hv : (ctxOfE (glat s i)).ref v = some U) (hkp : U.keepable = true)
    (hv' : (ctxOfE (glat s i')).ref v' = some U') (hkp' : U'.keepable = true)
    (hU : U.etaInj = true) (hU' : U'.etaInj = true)
    (hn : NamesE (fmapL hF M₀ t.1 (.step v .keep)) z)
    (hn' : NamesE (fmapL hF M₀ t.1 (.step v' .keep)) z) : v = v' := by
  obtain ⟨c, hc⟩ := h
  set i₀ := max i i'
  have hsuf : ∀ {j : ℕ}, j ≤ i₀ → glat s j <:+ glat s i₀ := fun hj =>
    gnet_lang_suffix hF hM₀ (by omega) (live_gbirth hF hM₀ s.2 (Nat.le_add_right _ _))
  have hv₀ := (ctxOfE_le_of_suffix (hsuf (le_max_left i i'))).ref hv
  have hv₀' := (ctxOfE_le_of_suffix (hsuf (le_max_right i i'))).ref hv'
  have hkv : (ctxOfE (glat s i₀)).kView (lkd t) (.step v .keep) = some U :=
    (Ctx.le_boxIn_kView _ _) _ _ (Ctx.boxIn_keep_of' hF hv₀ hkp)
  have hkv' : (ctxOfE (glat s i₀)).kView (lkd t) (.step v' .keep) = some U' :=
    (Ctx.le_boxIn_kView _ _) _ _ (Ctx.boxIn_keep_of' hF hv₀' hkp')
  obtain ⟨hfcl, hag, -⟩ := gfwd_at hM₀ hc i₀
  have hlive : (gnet hF M₀ (grnd s t i₀)).Live (c :: s.1) :=
    hc ▸ live_gbirth hF hM₀ t.2 (Nat.le_add_right _ _)
  have hkind : (gnet hF M₀ (grnd s t i₀)).kind (c :: s.1) = lkd t :=
    hc ▸ kind_at hM₀ t (Nat.le_add_right _ _)
  have hinj := namesInj_gnet hV hF hM₀ (grnd s t i₀) c s.1 hlive
  rw [hkind, ← hc] at hinj
  rw [← hag _ _ hkv] at hn
  rw [← hag _ _ hkv'] at hn'
  exact hinj v v' U U' z (((ctxOfE_le_of_suffix hfcl).kView _) _ _ hkv)
    (((ctxOfE_le_of_suffix hfcl).kView _) _ _ hkv') hU hU' hn hn'

end GArrow

end V12M
