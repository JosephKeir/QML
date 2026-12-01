import QML.QML_v12m_GItems
import QML.QML_v12m_BAbs

/-!
# QML v12m — the growing tree: abstracting a variable's items under 4

`BArrow`'s abstraction (`QML_v12m_BAbs.lean`) made for 4, over item maps.  Realising a new
variable `c : A` of the source along an arrow needs two identities between formulas of the
source's `□` view (with `c` the newest variable, `l.length`):

* ⭐`instantiate_gtup_gabs`: a formula `ψ` is its **abstraction** (`gabs`: `c`'s items go to the
  components of the slot `bnd 0 : A.gc`, where `gPath` says, every other item stays) instantiated
  at the **tuple** of `c`'s items (`gtup`).  So `□ψ` gives `□∃y. ψ̃(y)`, a formula about the older
  variables only.
* ⭐`subst_gext_gabs`: an arrow's item map `f` extended by the fresh realisation `c ↦ z`
  (`gextF`) sends `ψ` to the abstraction sent by `f` and opened at `z` — the Henkin instance the
  target realises.

Both the abstraction and the extension are item maps, so their substitutions are well formed and
coherent by `GArrow.coh_itemS`.  The extension takes any item map `f`, so it serves the growing
tree's arrows, whose lifted roots go to existing addresses.

Everything is stated for an edge's view `Ctx.kView k`: the `□` view (`k = none`), or the `◇_x`
view of a child made for `◇_x` (`k = some x`, `x` older than `c`: `KOld`).  An item map already
sends `x.dia` where the edge says, and the abstraction leaves it alone, so one proof serves both
kinds of edge (B needs a second copy, `QML_v12m_BDia.lean`).  The tuple is a term of the `□` view,
weakened into the edge's view (`at_gPath_gtupB`).
-/

namespace V12M

-- The network translates views into flat languages, which have no witnesses: `NoArrowWit` is a
-- scope assumption (no arrow witnesses: `Opt` off, or T and 4 with it; docs §12.55, §12.56)
set_option linter.unusedSectionVars false

variable [ModalSys]

/-- ⭐**An edge kind the network can make**: a child made for `◇_x` only with `keepOpt` off.
    Under T and 4 with `Opt` a `◇_x` view's content is `x.keep.at`, read off `x.keep`'s entry,
    so it cannot be sent to a variable of its own: those children are `□` children (M1's one kind
    of child, docs §12.56). -/
def KindOk (k : Option VarSymb) : Prop := ∀ x, k = some x → ModalSys.keepOpt = false


theorem kindOk_none : KindOk none := fun _ h => nomatch h

/-- `KindOk k`: the `□` kind, `keepOpt` off, or a hypothesis. -/
macro "kok" : tactic => `(tactic| first
  | exact kindOk_none
  | exact fun _ _ => by keepopt_off
  | assumption)

namespace Ctx


/-- The view's entry at a level step depends only on the address before it. -/
theorem boxIn_step_congr {Γ Γ' : Ctx} {u : VarSymb} (h : Γ.ref u = Γ'.ref u) (s : Step) :
    Γ.boxIn (.step u s) = Γ'.boxIn (.step u s) := by
  cases s <;> simp only [Ctx.boxIn, h]


theorem diaIn_step_congr {Γ Γ' : Ctx} {u : VarSymb} (h : Γ.ref u = Γ'.ref u) (x : VarSymb)
    (s : Step) (hk : ModalSys.keepOpt = false := by keepopt_off) :
    Γ.diaIn x (.step u s) = Γ'.diaIn x (.step u s) := by
  cases s with
  | dia =>
      by_cases hux : u = x
      · subst hux
        change (if ModalSys.keepOpt = false ∧ u = u then
            (match Γ.ref u with | some (.VTypeDia X) => some X | _ => none) else none) =
          (if ModalSys.keepOpt = false ∧ u = u then
            (match Γ'.ref u with | some (.VTypeDia X) => some X | _ => none) else none)
        rw [h]
      · change (if ModalSys.keepOpt = false ∧ u = x then _ else none) =
          (if ModalSys.keepOpt = false ∧ u = x then _ else none)
        rw [if_neg (fun e => hux e.2), if_neg (fun e => hux e.2)]
  | box => exact boxIn_step_congr h .box
  | keep => exact boxIn_step_congr h .keep
  | up k i => exact boxIn_step_congr h (.up k i)
  | fst => exact boxIn_step_congr h .fst
  | snd => exact boxIn_step_congr h .snd
  | here => exact boxIn_step_congr h .here
  | «at» =>
      change (if ModalSys.keepOpt = true ∧ u = .step x .keep then _ else none) =
        (if ModalSys.keepOpt = true ∧ u = .step x .keep then _ else none)
      rw [if_neg (fun e => by rw [hk] at e; cases e.1),
        if_neg (fun e => by rw [hk] at e; cases e.1)]

/-- ⭐The view an edge translates: the `□` view, or for a child made for `◇_x` the `◇_x` view
    (B's edge kinds). -/
def kView (Γ : Ctx) : Option VarSymb → Ctx
  | none => Γ.boxIn
  | some x => Γ.diaIn x

instance {Γ : Ctx} [Γ.NoSlots] {k : Option VarSymb} : (Γ.kView k).NoSlots := by
  cases k <;> (unfold kView; infer_instance)


theorem le_boxIn_kView (Γ : Ctx) : ∀ k : Option VarSymb, Γ.boxIn.Le (Γ.kView k)
  | none => Le.refl _
  | some x => le_boxIn_diaIn Γ x

theorem Le.kView {Γ Γ' : Ctx} (h : Γ.Le Γ') : ∀ k : Option VarSymb, (Γ.kView k).Le (Γ'.kView k)
  | none => h.boxIn
  | some x => h.diaIn x


theorem kView_step_congr {Γ Γ' : Ctx} {u : VarSymb} (h : Γ.ref u = Γ'.ref u) :
    ∀ (k : Option VarSymb) (s : Step) (_hk : KindOk k := by kok),
      Γ.kView k (.step u s) = Γ'.kView k (.step u s)
  | none, s, _ => boxIn_step_congr h s
  | some x, s, hk => diaIn_step_congr h x s (hk x rfl)


/-- ⭐**A view does not see the context's own witnesses**: it reads declarations only. -/
theorem kView_addWit_ty {Γ : Ctx} {n : ℕ} (hn : Γ.RootFresh (.free n)) (X : VarType)
    (k : Option VarSymb) (hk : KindOk k) : ∀ v, (Γ.addWit n X).kView k v = Γ.kView k v
  | .root _ => by cases k <;> rfl
  | .step u s => kView_step_congr (Ctx.addWit_ref hn X u) k s hk

/-- A view reads its context only through what it reaches: reaching less, it declares less. -/
theorem kView_ty_of_ref {Γ Γ' : Ctx}
    (href : ∀ {u : VarSymb} {T : VarType}, Γ.ref u = some T → Γ'.ref u = some T) :
    ∀ (k : Option VarSymb) (v : VarSymb) (T : VarType), Γ.kView k v = some T →
      Γ'.kView k v = some T := by
  have hb : ∀ (v : VarSymb) (T : VarType), Γ.boxIn v = some T → Γ'.boxIn v = some T := by
    intro v T hv
    match v with
    | .step u .box =>
        obtain ⟨hk, hu⟩ := boxIn_box hv
        exact boxIn_box_of hk (href hu)
    | .step u .keep =>
        obtain ⟨hF, hu, hk⟩ := boxIn_keep hv
        exact boxIn_keep_of' hF (href hu) hk
    | .root _ => cases hv
    | .step _ .fst => cases hv
    | .step _ .snd => cases hv
    | .step _ .dia => cases hv
    | .step _ .here => cases hv
    | .step _ .at => cases hv
    | .step _ (.up _ _) => cases hv
  intro k v T hv
  cases k with
  | none => exact hb v T hv
  | some x =>
      match v with
      | .step u .dia =>
          obtain ⟨hk, rfl, hx⟩ := diaIn_dia hv
          change (if ModalSys.keepOpt = false ∧ u = u then
            (match Γ'.ref u with | some (.VTypeDia X) => some X | _ => none) else none) = some T
          rw [if_pos ⟨hk, rfl⟩, href hx]
      | .step u .at =>
          obtain ⟨hk, rfl, hx⟩ := diaIn_at hv
          change (if ModalSys.keepOpt = true ∧ VarSymb.step x .keep = .step x .keep then
            (match Γ'.ref x with | some (.VTypeDia X) => some X | _ => none) else none) = some T
          rw [if_pos ⟨hk, rfl⟩, href hx]
      | .step u .box => exact hb (.step u .box) T hv
      | .step u .keep => exact hb (.step u .keep) T hv
      | .root _ => cases hv
      | .step _ .fst => cases hv
      | .step _ .snd => cases hv
      | .step _ .here => cases hv
      | .step _ (.up _ _) => cases hv

/-- A view's witnesses are read off what the context reaches. -/
theorem kView_wit_of_ref {Γ Γ' : Ctx}
    (href : ∀ {u : VarSymb} {T : VarType}, Γ.ref u = some T → Γ'.ref u = some T)
    (k : Option VarSymb) (y : VarSymb) (Y : VarType) (h : (Γ.kView k).wit y = some Y) :
    (Γ'.kView k).wit y = some Y := by
  cases k <;>
  · obtain ⟨hO, hk, hu⟩ := boxIn_wit.mp h
    exact boxIn_wit.mpr ⟨hO, hk, href hu⟩

/-- The view of a context with a witness root is no larger than the context's: the declaration
    only hides, and adds a witness no view sees. -/
theorem Le.kView_addWit (Γ : Ctx) (n : ℕ) (X : VarType) (k : Option VarSymb) (_hk : KindOk k)
    (hU : ModalSys.upOn = false := by up_false) :
    ((Γ.addWit n X).kView k).Le (Γ.kView k) :=
  ⟨kView_ty_of_ref Ctx.addWit_ref_some k,
    kView_wit_of_ref Ctx.addWit_ref_some k,
    fun hU' => absurd hU' (by rw [hU]; decide)⟩

end Ctx

namespace GArrow

open BArrow

variable {σ : Signature}

/-! ## Item images -/

/-- Item images are projection paths. -/
theorem ppath_gPath : ∀ (R : VarType) (q : List Step) (s : Step), PPath (gPath R q s)
  | .VTypeProd A _, .fst :: q, s => fun t ht => by
      rcases List.mem_cons.mp ht with rfl | ht
      · rfl
      · exact ppath_gPath A q s t ht
  | .VTypeProd _ B, .snd :: q, s => fun t ht => by
      rcases List.mem_cons.mp ht with rfl | ht
      · rfl
      · exact ppath_gPath B q s t ht
  | .VTypeBox A, .here :: q, s => fun t ht => by
      rcases List.mem_cons.mp ht with rfl | ht
      · rfl
      · exact ppath_gPath A q s t ht
  | .VTypeBox _, [], .box => fun t ht => by rw [List.mem_singleton.mp ht]; rfl
  | .VTypeBox _, [], .keep => fun t ht => by
      change t ∈ cond ModalSys.keepOnly [.fst] [.snd] at ht
      revert ht
      cases ModalSys.keepOnly <;> intro ht <;> (rw [List.mem_singleton.mp ht]; rfl)
  | .VTypeBox _, [], .fst | .VTypeBox _, [], .snd | .VTypeBox _, [], .dia
  | .VTypeBox _, [], .here => fun _ ht => by cases ht
  | .VTypeProd _ _, [], _ | .VTypeProd _ _, .box :: _, _ | .VTypeProd _ _, .dia :: _, _
  | .VTypeProd _ _, .keep :: _, _ | .VTypeProd _ _, .here :: _, _ => fun _ ht => by cases ht
  | .VTypeBox _, [], (.up _ _) | .VTypeProd _ _, (.up _ _) :: _, _
  | .VTypeBox _, (.up _ _) :: _, _ => fun _ ht => by cases ht
  | .VTypeBox _, .fst :: _, _ | .VTypeBox _, .snd :: _, _ | .VTypeBox _, .box :: _, _
  | .VTypeBox _, .dia :: _, _ | .VTypeBox _, .keep :: _, _ => fun _ ht => by cases ht
  | .VTypeDia _, _, _ | .Var, _, _ | .VTypeOne, _, _ => fun _ ht => by cases ht
  | .VTypeProd _ _, .at :: _, _ | .VTypeBox _, .at :: _, _ => fun _ ht => by cases ht
  | .VTypeBox _, [], .at => fun _ ht => by cases ht

/-! ## The tuple of a variable's items -/

/-- The annotation of `gtupB`. -/
def gtupAnnB : VarSymb → (R : VarType) → (b : Bool) → Ann (R.gcB b)
  | _, .Var, _ => .one
  | _, .VTypeOne, _ => .one
  | u, .VTypeProd A B, b => .prod (gtupAnnB (.step u .fst) A b) (gtupAnnB (.step u .snd) B b)
  | u, .VTypeBox A, true =>
      .prod (Ann.eta (.step u .keep) (.VTypeBox A)) (gtupAnnB (.step u .here) A true)
  | u, .VTypeBox A, false =>
      .prod (Ann.eta (.step u .box) A) (Ann.eta (.step u .keep) (.VTypeBox A))
  | u, .VTypeDia A, _ => Ann.eta (.step u .keep) (.VTypeDia A)

/-- The items of `u : R` under 4 as one term of the `□` view, for a value `b` of
    `ModalSys.keepOnly`: a `□A` component contributes its contents and its kept object (under
    T + 4 the kept object and the items of its value here), a `◇A` component its kept object. -/
def gtupB (hF : ModalSys.Four = true) {Γ : Ctx} : (u : VarSymb) → (R : VarType) → (b : Bool) →
    ModalSys.keepOnly = b → Γ.ref u = some R → Term σ Γ.boxIn (R.gcB b) (gtupAnnB u R b)
  | _, .Var, _, _, _ => .unit
  | _, .VTypeOne, _, _, _ => .unit
  | u, .VTypeProd A B, b, hb, h =>
      .pair (gtupB hF (.step u .fst) A b hb (Ctx.ref_fst_of h))
        (gtupB hF (.step u .snd) B b hb (Ctx.ref_snd_of h))
  | u, .VTypeBox A, true, hb, h =>
      .pair (Term.eta (.step u .keep) (.VTypeBox A) (Ctx.ref_keep_of' hF h rfl))
        (gtupB hF (.step u .here) A true hb (Ctx.ref_here_of (ModalSys.keepOnly_flags hb).1 h))
  | u, .VTypeBox A, false, hb, h =>
      .pair (Term.eta (.step u .box) A (Ctx.ref_boxIn_of hb h))
        (Term.eta (.step u .keep) (.VTypeBox A) (Ctx.ref_keep_of' hF h rfl))
  | u, .VTypeDia A, _, _, h => Term.eta (.step u .keep) (.VTypeDia A) (Ctx.ref_keep_of' hF h rfl)

/-- ⭐The items of `u : R` under 4, as one term of the `□` view of type `R.gc`. -/
abbrev gtup (hF : ModalSys.Four = true) {Γ : Ctx} (u : VarSymb) (R : VarType)
    (h : Γ.ref u = some R) : Term σ Γ.boxIn R.gc (gtupAnnB u R ModalSys.keepOnly) :=
  gtupB hF u R ModalSys.keepOnly rfl h


/-- ⭐An entry holding the tuple of `u : U` (weakened into a larger context), read where `gPath`
    sends the item `v.s` of `v = u.q`, is the item itself. -/
theorem at_gPath_gtupB (hF : ModalSys.Four = true) {Γ Δ : Ctx} (hle : Γ.boxIn.Le Δ)
    (θ : Subst σ Δ) (b : Bool) (hb : ModalSys.keepOnly = b) {s : Step} (hs : s.isStruct = false)
    {T : VarType} :
    ∀ (U : VarType) (q : List Step) {U' : VarType} (u w : VarSymb) (hu : Γ.ref u = some U),
      PPath q → U.walk q = some U' → θ.at w = .tm (Term.mono hle (gtupB hF u U b hb hu)) →
      ∀ (v : VarSymb), v = u.ext q → ∀ (hit : Γ.boxIn.ref (.step v s) = some T),
        θ.at (w.ext (gPath U q s)) = .tm (Term.mono hle (Term.eta (.step v s) T hit))
  | U, [], U', u, w, hu, _, _, hw, v, hv, hit => by
      subst v
      change Γ.boxIn.ref (.step u s) = some T at hit
      rw [Ctx.ref_nonproj _ (show (VarSymb.step u s).lastProj = false from hs)] at hit
      cases s with
      | box =>
          obtain ⟨hk, hu'⟩ := Ctx.boxIn_box hit
          rw [hu] at hu'
          cases hu'
          obtain rfl : b = false := hb.symm.trans hk
          change θ.at (.step w .fst) = _
          rw [Subst.at_proj _ _ rfl, hw]
          rfl
      | keep =>
          obtain ⟨-, hu', hk⟩ := Ctx.boxIn_keep hit
          rw [hu] at hu'
          cases hu'
          cases T with
          | VTypeBox A =>
              cases b with
              | false =>
                  change θ.at (w.ext (cond ModalSys.keepOnly [.fst] [.snd])) = _
                  rw [hb]
                  change θ.at (.step w .snd) = _
                  rw [Subst.at_proj _ _ rfl, hw]
                  rfl
              | true =>
                  change θ.at (w.ext (cond ModalSys.keepOnly [.fst] [.snd])) = _
                  rw [hb]
                  change θ.at (.step w .fst) = _
                  rw [Subst.at_proj _ _ rfl, hw]
                  rfl
          | VTypeDia A =>
              cases b <;> exact hw
          | _ => cases hk
      | dia => cases hit
      | «at» => cases hit
      | up _ _ => cases hit
      | _ => cases hs
  | U, t :: q, U', u, w, hu, hp, hq, hw, v, hv, hit => by
      have hq' : PPath q := fun s' hs' => hp s' (by simp [hs'])
      cases t with
      | fst =>
          cases U with
          | VTypeProd X Y =>
              have hw' : θ.at (.step w .fst) = .tm (Term.mono hle (gtupB hF (.step u .fst) X b hb
                  (Ctx.ref_fst_of hu))) := by
                rw [Subst.at_proj _ _ rfl, hw]
                rfl
              exact at_gPath_gtupB hF hle θ b hb hs X q _ _ _ hq' hq hw' v hv hit
          | _ => cases hq
      | snd =>
          cases U with
          | VTypeProd X Y =>
              have hw' : θ.at (.step w .snd) = .tm (Term.mono hle (gtupB hF (.step u .snd) Y b hb
                  (Ctx.ref_snd_of hu))) := by
                rw [Subst.at_proj _ _ rfl, hw]
                rfl
              exact at_gPath_gtupB hF hle θ b hb hs Y q _ _ _ hq' hq hw' v hv hit
          | _ => cases hq
      | here =>
          cases U with
          | VTypeBox X =>
              have hT : ModalSys.T = true := by
                cases hT : ModalSys.T
                · simp [VarType.walk, VarType.step, hT] at hq
                · rfl
              have hk : ModalSys.keepOnly = true := by simp [ModalSys.keepOnly, hT, hF]
              obtain rfl : b = true := hb.symm.trans hk
              have hq'' : X.walk q = some U' := by
                simpa [VarType.walk, VarType.step, hT] using hq
              have hw' : θ.at (.step w .snd) = .tm (Term.mono hle (gtupB hF (.step u .here) X
                  true hb (Ctx.ref_here_of hT hu))) := by
                rw [Subst.at_proj _ _ rfl, hw]
                rfl
              exact at_gPath_gtupB hF hle θ true hb hs X q _ _ _ hq' hq'' hw' v hv hit
          | _ => cases hq
      | box => exact absurd (hp .box (by simp)) (by decide)
      | dia => exact absurd (hp .dia (by simp)) (by decide)
      | keep => exact absurd (hp .keep (by simp)) (by decide)
      | up k i => exact nomatch hp (.up k i) (by simp)
      | «at» => exact absurd (hp .at (by simp)) (by decide)

/-! ## The views of an edge -/

/-- An item of a view is a reachable address followed by a level step. -/
theorem kView_item {Γ : Ctx} [Γ.Flat] {k : Option VarSymb} {v : VarSymb} {T : VarType}
    (h : Γ.kView k v = some T) (hk : KindOk k := by kok) :
    ∃ u s, v = .step u s ∧ PPath u.path ∧ ∃ U, Γ.ref u = some U := by
  cases k with
  | none => exact boxIn_item h
  | some x => exact diaIn_item h (hk x rfl)

/-- A witness of an edge's view is absurd. -/
theorem kView_wit_absurd [ModalSys.NoArrowWit]
    {Γ : Ctx} {k : Option VarSymb} {y : VarSymb} {X : VarType}
    (h : (Γ.kView k).wit y = some X) : False := by
  cases k <;> exact nomatch (Ctx.boxIn_noWit Γ y).symm.trans h

/-- A witness clause of an edge's view, with nothing to check. -/
macro "kview_nowit" : tactic => `(tactic| first
  | exact fun _ _ _ h => (kView_wit_absurd h).elim
  | exact fun _ _ _ h => (kView_wit_absurd (k := none) h).elim)

/-- An edge's view declares no identity content. -/
theorem kView_noAt (Γ : Ctx) {k : Option VarSymb} (hk : KindOk k) (y : VarSymb) (X : VarType) :
    Γ.kView k (.step y .at) = some X → False := by
  cases k with
  | none => exact fun h => nomatch h
  | some x =>
      intro h
      have := (Ctx.diaIn_at h).1
      rw [hk x rfl] at this
      cases this

/-- An edge's view has no witnesses. -/
theorem kView_noWit [ModalSys.NoArrowWit]
    (Γ : Ctx) (k : Option VarSymb) (y : VarSymb) : (Γ.kView k).wit y = none := by
  cases k <;> exact Ctx.boxIn_noWit Γ y

theorem ok_itemS_kView [ModalSys.NoArrowWit] {Γ : Ctx} [Γ.Flat] {k : Option VarSymb} {Δ : Ctx}
    {f : VarSymb → VarSymb} (hf : ItemOk (Γ.kView k) Δ f) (hk : KindOk k := by kok) :
    Subst.Ok (Γ.kView k) (itemS σ Δ f) :=
  ok_itemS hf (fun _ _ _ hT => by
    obtain ⟨u, s, e, -, -⟩ := kView_item hT hk
    exact ⟨u, s, e⟩) fun _ y _ h => nomatch (kView_noWit _ k y).symm.trans h

theorem coh_itemS_kView [ModalSys.NoArrowWit] {Γ : Ctx} [Γ.Flat] {k : Option VarSymb} {Δ : Ctx}
    {f : VarSymb → VarSymb} (hf : ItemOk (Γ.kView k) Δ f) (hk : KindOk k := by kok)
    (hhome : Subst.HomesFit (Γ.kView k) (itemS σ Δ f) := by homes_fit) :
    Subst.Coh (itemIdx f) (Γ.kView k) (itemS σ Δ f) :=
  coh_itemS (hhome := hhome) hf (fun _ _ _ hT => by
    obtain ⟨u, s, e, hu, _⟩ := kView_item hT hk
    exact ⟨u, s, e, hu⟩) (fun _ y _ h => nomatch (kView_noWit _ k y).symm.trans h)
    (kView_noAt _ hk)

/-- The witness of an edge's view, if any, is not the variable `c`. -/
structure KOld (k : Option VarSymb) (c : ℕ) : Prop where
  old : ∀ x, k = some x → x.rt ≠ .free c
  /-- The kind is one the network makes (`KindOk`). -/
  kind : KindOk k

instance {k : Option VarSymb} {c : ℕ} :
    CoeFun (KOld k c) (fun _ => ∀ x, k = some x → x.rt ≠ .free c) := ⟨KOld.old⟩

/-- `kok` also reads the kind off an edge's age condition in context. -/
macro_rules | `(tactic| kok) => `(tactic| exact KOld.kind ‹_›)


theorem kOld_none (c : ℕ) : KOld none c := ⟨fun _ h => (nomatch h), kindOk_none⟩

/-- A declared witness is older than the next variable. -/
theorem kOld_someC {Γ : Ctx} {n : ℕ} (hn : Γ.RootFresh (.free n)) {x : VarSymb} {X : VarType}
    (hx : Γ.ref x = some X) (hk : KindOk (some x) := by kok) : KOld (some x) n := by
  refine ⟨?_, hk⟩
  intro x' e
  cases e
  intro h
  rw [Ctx.ref_none_of_rootFresh hn.ty x h] at hx
  cases hx

theorem kOld_someE {l : List Entry} {x : VarSymb} {X : VarType}
    (hx : (ctxOfE l).ref x = some X) (hk : KindOk (some x) := by kok) : KOld (some x) l.length :=
  kOld_someC (ctxOfE_fresh le_rfl) hx hk

theorem kOld_some {l : List VarType} {x : VarSymb} {X : VarType}
    (hx : (ctxOf l).ref x = some X) (hk : KindOk (some x) := by kok) : KOld (some x) l.length :=
  kOld_someC (ctxOf_fresh le_rfl) hx hk

/-- An item of the new variable in an edge's view is an item of its `□` view. -/
theorem kView_boxIn {Γ : Ctx} {k : Option VarSymb} {c : ℕ} (hk : KOld k c)
    {u : VarSymb} (hrt : u.rt = .free c) {s : Step} {T : VarType}
    (h : Γ.kView k (.step u s) = some T) (hkk : KindOk k := by kok) :
    Γ.boxIn (.step u s) = some T := by
  cases k with
  | none => exact h
  | some x =>
      cases s with
      | dia =>
          have := (Ctx.diaIn_dia h).2.1
          exact absurd (by rw [← this]; exact hrt) (hk x rfl)
      | box => exact h
      | keep => exact h
      | up _ _ => exact h
      | fst => exact h
      | snd => exact h
      | here => exact h
      | «at» =>
          have := (Ctx.diaIn_at h).1
          rw [hkk x rfl] at this
          cases this

/-- An item of an older variable is in the older view. -/
theorem kView_insert_old {Γ : Ctx} {n : ℕ} {A : VarType} {u : VarSymb} (h : u.rt ≠ .free n)
    (k : Option VarSymb) (s : Step) (hkk : KindOk k := by kok) :
    (Γ.insert (.free n) A).kView k (.step u s) = Γ.kView k (.step u s) :=
  Ctx.kView_step_congr (Ctx.ref_insert_ne A h) k s hkk

theorem kView_old {A : VarType} {l : List VarType} {u : VarSymb} (h : u.rt ≠ .free l.length)
    (k : Option VarSymb) (s : Step) (hkk : KindOk k := by kok) :
    (ctxOf (A :: l)).kView k (.step u s) = (ctxOf l).kView k (.step u s) :=
  kView_insert_old h k s hkk

theorem kView_oldE {A : VarType} {l : List Entry} {u : VarSymb} (h : u.rt ≠ .free l.length)
    (k : Option VarSymb) (s : Step) (hkk : KindOk k := by kok) :
    (ctxOfE (.decl A :: l)).kView k (.step u s) = (ctxOfE l).kView k (.step u s) :=
  kView_insert_old h k s hkk

/-! ## Abstraction -/

/-- The item map of abstracting the variable `c : A`: its items go where `gPath` sends them in
    the slot `bnd 0`, the others (`x.dia` included) stay. -/
def gabsF (A : VarType) (c : ℕ) (v : VarSymb) : VarSymb :=
  match v with
  | .step u s => if u.rt = .free c then (VarSymb.root (.bnd 0)).ext (gPath A u.path s) else v
  | .root _ => v

theorem gabsF_new {A : VarType} {c : ℕ} {u : VarSymb} (h : u.rt = .free c) (s : Step) :
    gabsF A c (.step u s) = (VarSymb.root (.bnd 0)).ext (gPath A u.path s) :=
  if_pos h

theorem gabsF_old {A : VarType} {c : ℕ} {u : VarSymb} (h : ¬ u.rt = .free c) (s : Step) :
    gabsF A c (.step u s) = .step u s :=
  if_neg h

/-- The context of the abstracted formula: the older variables' view and the slot. -/
abbrev gabsCtx (k : Option VarSymb) (A : VarType) (Γ : Ctx) : Ctx :=
  (Γ.kView k).insert (.bnd 0) A.gc

theorem gabsCtx_slots (k : Option VarSymb) (A : VarType) (Γ : Ctx) [Γ.Flat] :
    (gabsCtx k A Γ).SlotsFrom 1 :=
  (Ctx.NoSlots.slots (Γ := Γ.kView k)).insert A.gc

theorem itemOk_gabsF (hF : ModalSys.Four = true) {k : Option VarSymb} (A : VarType)
    (Γ : Ctx) [hf : Γ.Flat] (n : ℕ) (hk : KOld k n) (hkk : KindOk k := by kok) :
    ItemOk ((Γ.insert (.free n) A).kView k) (gabsCtx k A Γ) (gabsF A n) := by
  intro v T hl hv
  obtain ⟨u, s, rfl, -, U, hU⟩ := kView_item hv
  by_cases hrt : u.rt = .free n
  · rw [gabsF_new hrt]
    have hA : (Γ.insert (.free n) A).rootTy n = A := Ctx.rootTy_of (if_pos rfl)
    have h := ref_gItem hF (kView_boxIn hk hrt hv) hrt (Δ := gabsCtx k A Γ) (z := .bnd 0)
      (by rw [hA]; exact Ctx.ref_insert_root _ _ _)
    rwa [hA] at h
  · obtain ⟨r, hr⟩ := (reach_ppathC inferInstance hU).2
    rw [gabsF_old hrt, Ctx.ref_insert_ne _ (fun h => by
      change u.rt = _ at h
      rw [hr] at h
      cases h), Ctx.ref_nonproj _ hl]
    rw [kView_insert_old hrt _ _ hkk] at hv
    exact hv

/-- Weakening the abstracted context into the new variable's context. -/
theorem gabsCtx_le (k : Option VarSymb) (A : VarType) {Γ : Ctx} {n : ℕ}
    (hn : Γ.RootFresh (.free n)) :
    (gabsCtx k A Γ).Le (((Γ.insert (.free n) A).kView k).insert (.bnd 0) A.gc) :=
  ((Ctx.le_insert hn.rf A).kView k).insert (.bnd 0) A.gc

/-- ⭐The abstraction of a formula of the new variable's view (`□`, or `◇_x` for an older `x`),
    under 4. -/
def gabs [ModalSys.NoArrowWit]
    (hF : ModalSys.Four = true) (k : Option VarSymb) (A : VarType) (Γ : Ctx) [Γ.Flat] (n : ℕ)
    (hk : KOld k n) (ψ : WFF σ ((Γ.insert (.free n) A).kView k) 0) : WFF σ (gabsCtx k A Γ) 1 :=
  WFF.subst (itemIdx (gabsF A n)) (itemS σ (gabsCtx k A Γ) (gabsF A n))
    (ok_itemS_kView (itemOk_gabsF hF A Γ n hk)) (coh_itemS_kView (itemOk_gabsF hF A Γ n hk)
      (hhome := fun hU => absurd hF (by rw [ModalSys.noFour_of_upOn hU]; decide)))
    Ctx.NoSlots.slots (gabsCtx_slots k A Γ) ψ

/-! ## Instantiating the abstraction at the tuple -/

/-- ⭐A formula of the new variable's view is its abstraction instantiated at the tuple of the
    new variable's items. -/
theorem instantiate_gtup_gabs [ModalSys.NoArrowWit]
    (hF : ModalSys.Four = true) (k : Option VarSymb) (A : VarType)
    (Γ : Ctx) [Γ.Flat] (n : ℕ) (hn : Γ.RootFresh (.free n)) (hk : KOld k n)
    (ψ : WFF σ ((Γ.insert (.free n) A).kView k) 0) :
    WFF.instantiate Ctx.NoSlots.slots
      (Term.mono (Ctx.le_boxIn_kView _ k)
        (gtup hF (.root (.free n)) A (Ctx.ref_insert_root Γ (.free n) A)))
      (WFF.mono (gabsCtx_le k A hn) (gabs hF k A Γ n hk ψ)) = ψ := by
  have hs : (((Γ.insert (.free n) A).kView k).insert (.bnd 0) A.gc).SlotsFrom 1 :=
    (Ctx.NoSlots.slots (Γ := (Γ.insert (.free n) A).kView k)).insert A.gc
  unfold WFF.instantiate WFF.substRoot gabs
  rw [WFF.subst_mono (gabsCtx_le k A hn) _ _ _ (gabsCtx_slots k A Γ) hs]
  refine (WFF.subst_comp _ _ (Subst.idS σ _) _ _ _ _ Subst.ok_idS Subst.coh_idS _ _ _ ?_ ψ).trans
    (WFF.subst_id _ _ _ ψ)
  refine Subst.sim_of (hwit := by kview_nowit) ?_
  intro v T hl hv
  obtain ⟨u, s, rfl, hup, U, hU⟩ := kView_item hv
  have hs' : s.isStruct = false := hl
  change SubE.Sim T (.ren (.step u s))
    ((if s.isStruct then SubE.hide else .ren (gabsF A n (.step u s))).comp _ _ _)
  rw [if_neg (by simp [hs'])]
  by_cases hrt : u.rt = .free n
  · rw [gabsF_new hrt]
    change SubE.Sim T _ ((Subst.single (.bnd 0) _).at
      ((VarSymb.root (.bnd 0)).ext (gPath A u.path s)))
    have hwalk : A.walk u.path = some U := by
      have e := Ctx.ref_ext_ppath (Γ.insert (.free n) A) u.path (.root u.rt) hup
      rw [← VarSymb.eq_root_ext u, hU, hrt, Ctx.ref_insert_root] at e
      exact e.symm
    have hit : (Γ.insert (.free n) A).boxIn.ref (.step u s) = some T := by
      rw [Ctx.ref_nonproj _ hl]
      exact kView_boxIn hk hrt hv
    rw [at_gPath_gtupB hF (Ctx.le_boxIn_kView _ k) _ ModalSys.keepOnly rfl hs' A u.path
      (.root (.free n)) (.root (.bnd 0)) (Ctx.ref_insert_root Γ (.free n) A) hup hwalk
      (by change Subst.single (.bnd 0) _ (.root (.bnd 0)) = _; slot_rfl) u
      (by rw [← hrt]; exact VarSymb.eq_root_ext u) hit, Term.mono_eta]
    exact .ren_eta _ _
  · rw [gabsF_old hrt]
    change SubE.Sim T _ ((Subst.single (.bnd 0) _).at (.step u s))
    rw [Subst.single_at_ne (by
      change u.rt ≠ _
      obtain ⟨r, hr⟩ := (reach_ppathC inferInstance hU).2
      rw [hr]
      exact fun h => by cases h)]
    exact .refl _

end GArrow

end V12M
