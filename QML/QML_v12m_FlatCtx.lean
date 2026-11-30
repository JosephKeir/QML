import QML.QML_v12m_Presented
import QML.QML_v12m_CtxComm

/-!
# QML v12m — flat contexts and their initial parts

The network's node languages move from lists of types (`ctxOf l`) to the contexts themselves
(docs §12.57, "the node layer moves to contexts"): a node stores a **flat** context — declarations
and witnesses at free roots only — and the parts of it that a list's suffixes were are its
**initial parts** `Γ.upTo k`, the roots below `k`.

* `Root.Below`, `Ctx.upTo`, `Ctx.Flat`; `upTo` is below the context, monotone, idempotent.
* ⭐The step lemmas: `upTo (k + 1)` is `upTo k` with root `k` declared (`upTo_succ_decl`), a
  witness (`upTo_succ_wit`), or nothing (`upTo_succ_none`).
* The bridges to the list languages (`ctxOfW_upTo_suffix`: a suffix's context is the initial part
  of its length; `ImgOkC`) are in `QML_v12m_BSyntax`.
* `Ctx.FlatOK` (flat, no root both declared and a witness, witnesses only in the arrow regime);
  ⭐`FlatOK.presentedUpTo`, ⭐`FlatOK.presented`: every such context bounded by `n` is presented.
-/

namespace V12M

set_option linter.unusedSectionVars false

/-- A free root numbered below `k`. -/
def Root.Below (k : ℕ) : Root → Prop
  | .free r => r < k
  | .bnd _ => False

instance (k : ℕ) (r : Root) : Decidable (r.Below k) := by
  cases r <;> unfold Root.Below <;> infer_instance

theorem Root.Below.mono {k k' : ℕ} (h : k ≤ k') : ∀ {r : Root}, r.Below k → r.Below k'
  | .free _, hr => Nat.lt_of_lt_of_le hr h

variable [ModalSys]

/-- ⭐**The initial part of a context**: its declarations and witnesses at the free roots below `k`.
    The context counterpart of a list's suffix of length `k`. -/
def Ctx.upTo (Γ : Ctx) (k : ℕ) : Ctx where
  ty v := if v.rt.Below k then Γ v else none
  wit y := if y.rt.Below k then Γ.wit y else none
  wit_dia y X h := by
    split_ifs at h with hb
    rw [if_pos (show (VarSymb.step y .dia).rt.Below k from hb)]
    exact Γ.wit_dia y X h
  at_coh y T h := by
    split_ifs at h with hb
    rw [VarSymb.refAll_congr_rt y (g := Γ.ty) fun v hv => by rw [if_pos (by rw [hv]; exact hb)]]
    exact Γ.at_coh y T h

/-- A **flat** context: declarations and witnesses at free roots only, no root both declared and
    a witness, and no home (a root context: `⇑` reads nothing above it, docs §12.65). -/
class Ctx.Flat (Γ : Ctx) : Prop where
  ty : ∀ v T, Γ v = some T → ∃ r, v = .root (.free r)
  wit : ∀ y X, Γ.wit y = some X → ∃ r, y = .root (.free r)
  excl : ∀ y X, Γ.wit y = some X → Γ y = none
  home : Γ.home = none

/-- What a flat context's completion declares: roots, and the contents of witness roots. -/
theorem Ctx.Flat.full_decl {Γ : Ctx} (hf : Γ.Flat) {v : VarSymb} {U : VarType}
    (h : Γ.full v = some U) : (∃ r, v = .root (.free r)) ∨
      ∃ r X, v = .step (.root (.free r)) .dia ∧ Γ.wit (.root (.free r)) = some X := by
  change Γ.fullTy v = some U at h
  rcases v with r | ⟨v, s⟩
  · exact .inl (hf.ty _ _ h)
  · cases s
    case dia =>
      rw [Ctx.fullTy_dia] at h
      cases hw : Γ.wit v with
      | none => rw [hw] at h; exact .inl (hf.ty _ _ h)
      | some X =>
          obtain ⟨r, rfl⟩ := hf.wit _ _ hw
          exact .inr ⟨r, X, rfl, hw⟩
    all_goals exact .inl (hf.ty _ _ h)

/-- ⭐**A flat context is up-fresh**: the only items behind a step that its completion declares
    are witness roots' contents, and no witness root is declared, so none is a possible object. -/
theorem Ctx.Flat.upFreshWH {Γ : Ctx} (hf : Γ.Flat) : Γ.UpFreshWH := by
  refine Ctx.UpFreshWH.mk (fun Y t q T hY _ hT => ?_) fun _ h => by rw [hf.home] at h; cases h
  obtain ⟨d, U, hd, π, he, -, hπ⟩ := Ctx.ref_decomp _ _ hT
  have ht : t.isStruct = false := by rcases hY.step with rfl | rfl <;> rfl
  rcases VarSymb.ext_eq_step_ext he with ⟨α₁, α₂, rfl, -⟩ | ⟨β, rfl⟩
  · have := hπ t (by simp)
    rw [ht] at this
    cases this
  rw [VarSymb.ext_append] at he
  have hd' : (VarSymb.step Y t).ext β = d := by
    refine VarSymb.eq_of_rt_path ?_ ?_
    · have := congrArg VarSymb.rt he
      simp only [VarSymb.ext_rt] at this ⊢
      exact this
    · have := congrArg VarSymb.path he
      rw [VarSymb.ext_path ((VarSymb.step Y t).ext β), VarSymb.ext_path d] at this
      exact List.append_cancel_right this
  subst hd'
  rcases hf.full_decl hd with ⟨r, hr⟩ | ⟨r, X, hr, hw⟩
  · have := congrArg VarSymb.path hr
    simp [VarSymb.ext_path, VarSymb.path] at this
  · have hp : Y.path ++ t :: β = [Step.dia] := by
      have := congrArg VarSymb.path hr
      rw [VarSymb.ext_path] at this
      simpa [VarSymb.path] using this
    have hrt := congrArg VarSymb.rt hr
    rw [VarSymb.ext_rt] at hrt
    obtain ⟨hY0, hβ⟩ | ⟨-, hβ⟩ := List.append_eq_singleton_iff.mp hp
    swap
    · cases hβ
    obtain ⟨rfl, rfl⟩ := List.cons_eq_cons.mp hβ
    have hY' : Y = .root (.free r) := VarSymb.eq_of_rt_path hrt (by rw [hY0]; rfl)
    subst hY'
    obtain ⟨Z, hZ⟩ := hY
    change Γ.fullTy (.root (.free r)) = some _ at hZ
    rw [show Γ.fullTy (.root (.free r)) = Γ (.root (.free r)) from rfl, hf.excl _ _ hw] at hZ
    cases hZ

/-- A flat context has no slots. -/
instance (priority := low) Ctx.Flat.noSlots {Γ : Ctx} [hf : Γ.Flat] : Γ.NoSlots := by
  refine ⟨⟨fun v n hv _ => ?_, fun y n hy _ => ?_, fun _ => ?_, fun _ => hf.upFreshWH⟩⟩
  rotate_right
  · exact Ctx.HomeSlots.mk fun _ h => by rw [hf.home] at h; cases h
  · cases hc : Γ v with
    | none => rfl
    | some T =>
        obtain ⟨r, rfl⟩ := hf.ty _ _ hc
        cases hv
  · cases hc : Γ.wit y with
    | none => rfl
    | some X =>
        obtain ⟨r, rfl⟩ := hf.wit _ _ hc
        cases hy

/-- Declaring a free root keeps a context flat. -/
instance Ctx.Flat.insertFree {Γ : Ctx} [hf : Γ.Flat] (n : ℕ) (A : VarType) :
    (Γ.insert (.free n) A).Flat := by
  refine ⟨fun v T h => ?_, fun y X h => hf.wit y X (Ctx.insert_wit_some h), fun y X h => ?_,
    hf.home⟩
  · rw [Ctx.insert_apply] at h
    split_ifs at h with h₁
    · exact ⟨n, h₁⟩
    · exact hf.ty _ _ h
  · have hrt := Ctx.insert_wit_rt h
    rw [Ctx.insert_ne_rt hrt]
    exact hf.excl _ _ (Ctx.insert_wit_some h)

/-- Making a free root a witness keeps a context flat. -/
instance Ctx.Flat.addWit {Γ : Ctx} [hf : Γ.Flat] (n : ℕ) (X : VarType) :
    (Γ.addWit n X).Flat := by
  refine ⟨fun v T h => hf.ty v T (Ctx.addWit_ty_some h), fun y Y h => ?_, fun y Y h => ?_,
    hf.home⟩
  · rcases Ctx.addWit_wit h with h | ⟨rfl, -⟩
    · exact hf.wit _ _ h
    · exact ⟨n, rfl⟩
  · rw [Ctx.addWit_apply]
    split_ifs with hr
    · rfl
    · rcases Ctx.addWit_wit h with h | ⟨rfl, -⟩
      · exact hf.excl _ _ h
      · exact absurd rfl hr

namespace Ctx

variable {Γ Γ' : Ctx} {k k' : ℕ}

theorem upTo_apply (Γ : Ctx) (k : ℕ) (v : VarSymb) :
    Γ.upTo k v = if v.rt.Below k then Γ v else none := rfl

theorem upTo_wit (Γ : Ctx) (k : ℕ) (y : VarSymb) :
    (Γ.upTo k).wit y = if y.rt.Below k then Γ.wit y else none := rfl

theorem upTo_ref (Γ : Ctx) (k : ℕ) :
    ∀ v : VarSymb, (Γ.upTo k).ref v = if v.rt.Below k then Γ.ref v else none
  | .root _ => rfl
  | .step v s => by
      by_cases hs : s.isStruct = true
      · rw [ref_step_proj _ v hs, ref_step_proj _ v hs, upTo_ref Γ k v]
        change _ = if v.rt.Below k then _ else none
        split_ifs <;> rfl
      · rw [ref_step_nonproj _ v hs, ref_step_nonproj _ v hs]
        rfl

theorem upTo_le (Γ : Ctx) (k : ℕ) : (Γ.upTo k).Le Γ := by
  refine ⟨fun v T hv => ?_, fun y X hy => ?_, fun _ => trivial⟩
  · rw [upTo_apply] at hv
    split_ifs at hv
    exact hv
  · rw [upTo_wit] at hy
    split_ifs at hy
    exact hy

theorem upTo_mono (Γ : Ctx) (h : k ≤ k') : (Γ.upTo k).Le (Γ.upTo k') := by
  refine ⟨fun v T hv => ?_, fun y X hy => ?_, fun _ => trivial⟩
  · rw [upTo_apply] at hv ⊢
    split_ifs at hv with hb
    rw [if_pos (hb.mono h)]
    exact hv
  · rw [upTo_wit] at hy ⊢
    split_ifs at hy with hb
    rw [if_pos (hb.mono h)]
    exact hy

theorem Le.upTo (h : Γ.Le Γ') (k : ℕ) : (Γ.upTo k).Le (Γ'.upTo k) := by
  refine ⟨fun v T hv => ?_, fun y X hy => ?_, fun _ => trivial⟩
  · rw [upTo_apply] at hv ⊢
    split_ifs at hv with hb
    rw [if_pos hb]
    exact h.ty v T hv
  · rw [upTo_wit] at hy ⊢
    split_ifs at hy with hb
    rw [if_pos hb]
    exact h.wit y X hy

theorem upTo_upTo (Γ : Ctx) (k k' : ℕ) : (Γ.upTo k).upTo k' = Γ.upTo (min k k') := by
  refine Ctx.ext' (funext fun v => ?_) (funext fun y => ?_)
  · change (if v.rt.Below k' then (if v.rt.Below k then Γ v else none) else none) =
      if v.rt.Below (min k k') then Γ v else none
    cases hr : v.rt with
    | bnd _ => simp [Root.Below]
    | free r =>
      change (if r < k' then (if r < k then Γ v else none) else none) =
        if r < min k k' then Γ v else none
      by_cases h₁ : r < k' <;> by_cases h₂ : r < k
      · rw [if_pos h₁, if_pos h₂, if_pos (Nat.lt_min.mpr ⟨h₂, h₁⟩)]
      · rw [if_pos h₁, if_neg h₂, if_neg (fun h => h₂ (Nat.lt_min.mp h).1)]
      · rw [if_neg h₁, if_neg (fun h => h₁ (Nat.lt_min.mp h).2)]
      · rw [if_neg h₁, if_neg (fun h => h₁ (Nat.lt_min.mp h).2)]
  · change (if y.rt.Below k' then (if y.rt.Below k then Γ.wit y else none) else none) =
      if y.rt.Below (min k k') then Γ.wit y else none
    cases hr : y.rt with
    | bnd _ => simp [Root.Below]
    | free r =>
      change (if r < k' then (if r < k then Γ.wit y else none) else none) =
        if r < min k k' then Γ.wit y else none
      by_cases h₁ : r < k' <;> by_cases h₂ : r < k
      · rw [if_pos h₁, if_pos h₂, if_pos (Nat.lt_min.mpr ⟨h₂, h₁⟩)]
      · rw [if_pos h₁, if_neg h₂, if_neg (fun h => h₂ (Nat.lt_min.mp h).1)]
      · rw [if_neg h₁, if_neg (fun h => h₁ (Nat.lt_min.mp h).2)]
      · rw [if_neg h₁, if_neg (fun h => h₁ (Nat.lt_min.mp h).2)]

/-- Nothing is at or above `k`: the initial part is the whole context. -/
theorem upTo_eq_self (h : ∀ v, ¬ v.rt.Below k → Γ v = none)
    (hw : ∀ y, ¬ y.rt.Below k → Γ.wit y = none) (hh : Γ.home = none := by rfl)
    (hl : Γ.linked = false := by rfl) :
    Γ.upTo k = Γ := by
  refine Ctx.ext' (funext fun v => ?_) (funext fun y => ?_) hh.symm hl.symm
  · change (if v.rt.Below k then Γ v else none) = Γ v
    split_ifs with hb
    · rfl
    · exact (h v hb).symm
  · change (if y.rt.Below k then Γ.wit y else none) = Γ.wit y
    split_ifs with hb
    · rfl
    · exact (hw y hb).symm

theorem RootFresh.upTo_ge (h : k ≤ k') (Γ : Ctx) : (Γ.upTo k).RootFresh (.free k') := by
  refine ⟨fun v hv => ?_, fun y hy => ?_⟩
  · rw [upTo_apply, if_neg (by rw [hv]; exact Nat.not_lt.mpr h)]
  · rw [upTo_wit, if_neg (by rw [hy]; exact Nat.not_lt.mpr h)]

/-! ## The step lemmas -/

/-- Declaring at a root at or above `k` leaves the initial part below `k`. -/
theorem upTo_insert_ge {m : ℕ} (hm : k ≤ m) (Γ : Ctx) (A : VarType) :
    (Γ.insert (.free m) A).upTo k = Γ.upTo k := by
  refine Ctx.ext' (funext fun v => ?_) (funext fun y => ?_)
  · change (if v.rt.Below k then Γ.insert (.free m) A v else none) =
      if v.rt.Below k then Γ v else none
    split_ifs with hb
    · rw [insert_ne_rt (fun he => by rw [he] at hb; exact absurd hb (Nat.not_lt.mpr hm))]
    · rfl
  · rw [upTo_wit, upTo_wit]
    split_ifs with hb
    · rw [insert_wit_ne (fun he => by rw [he] at hb; exact absurd hb (Nat.not_lt.mpr hm))]
    · rfl

theorem upTo_addWit_ge {m : ℕ} (hm : k ≤ m) (Γ : Ctx) (X : VarType) :
    (Γ.addWit m X).upTo k = Γ.upTo k := by
  refine Ctx.ext' (funext fun v => ?_) (funext fun y => ?_)
  · change (if v.rt.Below k then Γ.addWit m X v else none) = if v.rt.Below k then Γ v else none
    split_ifs with hb
    · exact Ctx.addWit_ty_ne fun he => by rw [he] at hb; exact absurd hb (Nat.not_lt.mpr hm)
    · rfl
  change (if y.rt.Below k then (Γ.addWit m X).wit y else none) =
    if y.rt.Below k then Γ.wit y else none
  split_ifs with hb
  · exact Ctx.addWit_wit_ne X fun he => by
      rw [he] at hb; exact absurd hb (Nat.not_lt.mpr hm)
  · rfl

theorem upTo_succ_decl (hf : Γ.Flat) {A : VarType} (h : Γ (.root (.free k)) = some A)
    (hw : Γ.wit (.root (.free k)) = none) :
    Γ.upTo (k + 1) = (Γ.upTo k).insert (.free k) A := by
  refine Ctx.ext' (funext fun v => ?_) (funext fun y => ?_)
  · change (if v.rt.Below (k + 1) then Γ v else none) = (Γ.upTo k).insert (.free k) A v
    rw [insert_apply, upTo_apply]
    by_cases hv : v = .root (.free k)
    · subst hv
      rw [if_pos rfl]
      exact (if_pos (show (Root.free k).Below (k + 1) from Nat.lt_succ_self k)).trans h
    · rw [if_neg hv]
      cases hΓ : Γ v with
      | some T =>
          obtain ⟨r, rfl⟩ := hf.ty v T hΓ
          have hrk : r ≠ k := fun he => hv (by rw [he])
          have hab : (VarSymb.root (.free r)).rt ≠ .free k := fun he => hrk (by cases he; rfl)
          rw [if_neg hab]
          change (if r < k + 1 then some T else none) = if r < k then some T else none
          by_cases hlt : r < k
          · rw [if_pos (Nat.lt_succ_of_lt hlt), if_pos hlt]
          · rw [if_neg (by omega), if_neg hlt]
      | none =>
          split_ifs <;> rfl
  · rw [insert_wit_of_fresh (RootFresh.upTo_ge le_rfl Γ) y]
    change (if y.rt.Below (k + 1) then Γ.wit y else none) =
      if y.rt.Below k then Γ.wit y else none
    cases hΓ : Γ.wit y with
    | some X =>
        obtain ⟨r, rfl⟩ := hf.wit y X hΓ
        change (if r < k + 1 then some X else none) = if r < k then some X else none
        by_cases hrk : r = k
        · subst hrk; rw [hw] at hΓ; cases hΓ
        · by_cases hlt : r < k
          · rw [if_pos (Nat.lt_succ_of_lt hlt), if_pos hlt]
          · rw [if_neg (by omega), if_neg hlt]
    | none => split_ifs <;> rfl

theorem upTo_succ_ty_none (hf : ∀ v T, Γ v = some T → ∃ r, v = .root (.free r))
    (h : Γ (.root (.free k)) = none) (v : VarSymb) : Γ.upTo (k + 1) v = Γ.upTo k v := by
  change (if v.rt.Below (k + 1) then Γ v else none) = if v.rt.Below k then Γ v else none
  cases hΓ : Γ v with
  | some T =>
      obtain ⟨r, rfl⟩ := hf v T hΓ
      change (if r < k + 1 then some T else none) = if r < k then some T else none
      by_cases hrk : r = k
      · subst hrk; rw [h] at hΓ; cases hΓ
      · by_cases hlt : r < k
        · rw [if_pos (Nat.lt_succ_of_lt hlt), if_pos hlt]
        · rw [if_neg (by omega), if_neg hlt]
  | none => split_ifs <;> rfl

theorem upTo_succ_none (hf : Γ.Flat) (h : Γ (.root (.free k)) = none)
    (hw : Γ.wit (.root (.free k)) = none) : Γ.upTo (k + 1) = Γ.upTo k := by
  refine Ctx.ext' (funext fun v => upTo_succ_ty_none hf.ty h v) (funext fun y => ?_)
  · change (if y.rt.Below (k + 1) then Γ.wit y else none) =
      if y.rt.Below k then Γ.wit y else none
    cases hΓ : Γ.wit y with
    | some X =>
        obtain ⟨r, rfl⟩ := hf.wit y X hΓ
        change (if r < k + 1 then some X else none) = if r < k then some X else none
        by_cases hrk : r = k
        · subst hrk; rw [hw] at hΓ; cases hΓ
        · by_cases hlt : r < k
          · rw [if_pos (Nat.lt_succ_of_lt hlt), if_pos hlt]
          · rw [if_neg (by omega), if_neg hlt]
    | none => split_ifs <;> rfl

theorem upTo_succ_wit (hf : Γ.Flat) (hO : ModalSys.Opt = true) (hk : ModalSys.keepOpt = false)
    {X : VarType} (h : Γ.wit (.root (.free k)) = some X) (hd : Γ (.root (.free k)) = none) :
    Γ.upTo (k + 1) = (Γ.upTo k).addWit k X := by
  refine Ctx.ext' (funext fun v => (upTo_succ_ty_none hf.ty hd v).trans
    (congrFun (Ctx.addWit_ty_of_fresh (Ctx.RootFresh.upTo_ge le_rfl Γ) X) v).symm)
    (funext fun y => ?_)
  · by_cases hy : y = .root (.free k)
    · subst hy
      rw [Ctx.addWit_wit_of hO hk (Ctx.RootFresh.upTo_ge le_rfl Γ)]
      exact (if_pos (show (Root.free k).Below (k + 1) from Nat.lt_succ_self k)).trans h
    · have hne : ((Γ.upTo k).addWit k X).wit y = (Γ.upTo k).wit y := by
        by_cases hrt : y.rt = .free k
        · change (if y.rt = .free k then (if _ ∧ _ ∧ y = _ then _ else none) else _) = _
          rw [if_pos hrt, if_neg (fun hc => hy hc.2.2),
            (Ctx.RootFresh.upTo_ge le_rfl Γ).wit y hrt]
        · exact Ctx.addWit_wit_ne X hrt
      rw [hne, upTo_wit, upTo_wit]
      cases hΓ : Γ.wit y with
      | none => split_ifs <;> rfl
      | some Y =>
          obtain ⟨r, rfl⟩ := hf.wit y Y hΓ
          have hrk : r ≠ k := fun he => hy (by rw [he])
          change (if r < k + 1 then some Y else none) = if r < k then some Y else none
          by_cases hlt : r < k
          · rw [if_pos (Nat.lt_succ_of_lt hlt), if_pos hlt]
          · rw [if_neg (by omega), if_neg hlt]

theorem upTo_zero (Γ : Ctx) : Γ.upTo 0 = Ctx.empty :=
  Ctx.ext' (funext fun v => by
      change (if v.rt.Below 0 then Γ v else none) = none
      rw [if_neg]; cases v.rt <;> simp [Root.Below])
    (funext fun y => by
      change (if y.rt.Below 0 then Γ.wit y else none) = none
      rw [if_neg]; cases y.rt <;> simp [Root.Below])

/-- A flat context **fit for presentation**: no root both declared and a witness, and witnesses
    only where arrow witnesses are in force. -/
structure FlatOK (Γ : Ctx) : Prop extends Γ.Flat where
  regime : ∀ y X, Γ.wit y = some X → ModalSys.Opt = true ∧ ModalSys.keepOpt = false

/-- ⭐**Every initial part of a flat context is presented**, root by root: a declared root by
    `insertFree`, a witness root by `witAt`, an empty one by nothing (the step lemmas). -/
def FlatOK.presentedUpTo (hf : Γ.FlatOK) : ∀ k, (Γ.upTo k).Presented
  | 0 => (upTo_zero Γ).symm ▸ inferInstance
  | k + 1 =>
      match hw : Γ.wit (.root (.free k)) with
      | none =>
          match hd : Γ (.root (.free k)) with
          | none => (upTo_succ_none hf.toFlat hd hw).symm ▸ FlatOK.presentedUpTo hf k
          | some _ =>
              (upTo_succ_decl hf.toFlat hd hw).symm ▸
                (FlatOK.presentedUpTo hf k).insertFree k (RootFresh.upTo_ge le_rfl Γ) _
      | some _ =>
          have hreg := hf.regime _ _ hw
          (upTo_succ_wit hf.toFlat hreg.1 hreg.2 hw
              (hf.excl _ _ hw)).symm ▸
            (FlatOK.presentedUpTo hf k).witAt k (RootFresh.upTo_ge le_rfl Γ) _

/-- ⭐**A flat context with nothing at or above `n` is presented.** -/
def FlatOK.presented (hf : Γ.FlatOK) {n : ℕ} (hn : Γ.upTo n = Γ) : Γ.Presented :=
  hn ▸ hf.presentedUpTo n

end Ctx


end V12M
