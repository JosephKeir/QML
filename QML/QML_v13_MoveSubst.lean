import QML.QML_v13_SubstLaws

/-!
# QML v13 — maps of trees and substitution

Spec §5.19, step 3.  A map of trees moves positions along `ρ` and renames roots along `ν`
(`View.Moves ρ V V' ν`).  Here: two maps in turn are one (`Term.move_move₂`, for any renamings,
equal where the source has roots), and moving commutes with substitution when the entries
correspond (`SubE.Moved`, `WFF.move_subst`), so with instantiation (`WFF.move_inst`).
-/

namespace V13

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-! ## Renamings that agree where it matters -/

/-- The same address along two maps that agree on its positions and on its root's name. -/
theorem VarSymb.move_congr₂ {ρ ρ' : Pos → Pos} {ν ν' : Root → Name} :
    ∀ {v : VarSymb}, v.All (fun p => ρ p = ρ' p) → ν v.rt = ν' v.rt → v.move ρ ν = v.move ρ' ν'
  | .root r, h, e => by
      simp only [VarSymb.move]
      rw [show ρ r.pos = ρ' r.pos from h]
      exact congrArg _ (congrArg _ e)
  | .step v s, h, e => by
      simp only [VarSymb.move]
      rw [VarSymb.move_congr₂ h.1 e]
      cases s with
      | fst => rfl
      | snd => rfl
      | box l => simp only [Step.move]; rw [show ρ l = ρ' l from h.2]
      | dia l => simp only [Step.move]; rw [show ρ l = ρ' l from h.2]

/-- A root of a pushed view's tree is a root of the view's, off the new position. -/
theorem View.typed_push_ne {V : View} {f : Bool} {r : Root} (h : (V.push f).tree.Typed r) :
    V.tree.Typed r ∧ r.pos ≠ V.new :=
  have h' := View.typed_push h
  ⟨h', V.ne_new h'.has⟩

/-- Two renamings in turn agree with a third at the roots of a pushed view. -/
theorem View.name_agree_push {V : View} {f : Bool} {ρ : Pos → Pos} {ν ν' ν'' : Root → Name}
    (en : ∀ r, V.tree.Typed r → ν' ⟨ρ r.pos, ν r⟩ = ν'' r) (l : Pos) :
    ∀ r, (V.push f).tree.Typed r → ν' ⟨upd ρ V.new l r.pos, ν r⟩ = ν'' r := fun r hr => by
  obtain ⟨hr, hn⟩ := View.typed_push_ne hr
  rw [upd_ne hn]
  exact en r hr

/-! ## Two maps in turn -/

mutual
  theorem Func.move_move₂ {ρ ρ' ρ'' : Pos → Pos} {ν ν' ν'' : Root → Name} {V V' V'' : View}
      (h : V.Moves ρ V' ν) (h' : V'.Moves ρ' V'' ν') (h'' : V.Moves ρ'' V'' ν'')
      (e : ∀ p, V.tree.Has p → ρ' (ρ p) = ρ'' p)
      (en : ∀ r, V.tree.Typed r → ν' ⟨ρ r.pos, ν r⟩ = ν'' r) :
      {n : ℕ} → (f : Func σ V n) → Func.move h' (Func.move h f) = Func.move h'' f
    | _, .F _ => rfl
    | _, .eval f t => by
        simp only [Func.move, Func.move_move₂ h h' h'' e en f, Term.move_move₂ h h' h'' e en t]

  /-- ⭐**Two maps of trees in turn are one**, for any renamings that agree at the source's
      roots. -/
  theorem Term.move_move₂ {ρ ρ' ρ'' : Pos → Pos} {ν ν' ν'' : Root → Name} {V V' V'' : View}
      (h : V.Moves ρ V' ν) (h' : V'.Moves ρ' V'' ν') (h'' : V.Moves ρ'' V'' ν'')
      (e : ∀ p, V.tree.Has p → ρ' (ρ p) = ρ'' p)
      (en : ∀ r, V.tree.Typed r → ν' ⟨ρ r.pos, ν r⟩ = ν'' r) :
      {T : VarType} → (t : Term σ V T) → Term.move h' (Term.move h t) = Term.move h'' t
    | _, .var v hv => Term.var_congr ((v.move_move' ρ ρ' ν ν').trans
        (VarSymb.move_congr₂ (hv.2.all.imp e) (en _ hv.2.typed))) _ _
    | _, .func f => by simp only [Term.move, Func.move_move₂ h h' h'' e en f]
    | _, .unit => rfl
    | _, .pair t s => by
        simp only [Term.move, Term.move_move₂ h h' h'' e en t, Term.move_move₂ h h' h'' e en s]
    | _, .boxtm t => by
        simp only [Term.move]
        exact congrArg _ (Term.move_move₂ _ _ _ (upd_agree₂ h.tree e _)
          (View.name_agree_push en _) t)
    | _, .diatm y hy t => by
        have e' := upd_agree₂ (f := true) h.tree e V''.new
        have en' := View.name_agree_push (f := true) en V'.new
        have ey : (y.move (upd ρ V.new V'.new) ν).move (upd ρ' V'.new V''.new) ν' =
            y.move (upd ρ'' V.new V''.new) ν'' := (y.move_move' _ _ _ _).trans
          (VarSymb.move_congr₂ (hy.elim fun _ h => h.1.2.all.imp e')
            (hy.elim fun _ h => en' _ h.1.2.typed))
        have hy₁ : ∃ X, V'.Poss (y.move (upd ρ V.new V'.new) ν) X := hy.imp fun _ => h.poss
        have hy₂ := hy₁.imp fun _ => h'.poss
        have hy₃ : ∃ X, V''.Poss (y.move (upd ρ'' V.new V''.new) ν'') X :=
          hy.imp fun _ => h''.poss
        have k := (h'.pushW _ hy₁ hy₂).trans_le
          ((V''.push true).openW_le_of_eq ey (View.Poss.wit hy₂) (View.Poss.wit hy₃))
        simp only [Term.move]
        refine Term.diatm_congr ey _ _ ?_
        rw [Term.move_mono_both (.refl _) _ _ k (fun _ _ => rfl), Term.mono_self]
        exact Term.move_move₂ _ _ _ (fun p hp => e' p (View.has_openW hp))
          (fun r hr => en' r (View.typed_openW hr)) t
end

/-! ## Entries along a map of trees -/

theorem Step.move_congr {ρ ρ' : Pos → Pos} {p : Pos} :
    ∀ {s : Step}, ρ (s.to p) = ρ' (s.to p) → s.move ρ = s.move ρ'
  | .fst, _ => rfl
  | .snd, _ => rfl
  | .box _, e => congrArg Step.box e
  | .dia _, e => congrArg Step.dia e

namespace SubE

/-- The positions an entry uses lie in `L`. -/
def In (L : Tree) : SubE σ → Prop
  | .hide => True
  | .ren w => w.All L.Has
  | .tm V _ _ ρ₀ _ => ∀ p, V.tree.Has p → L.Has (ρ₀ p)
  | .body z V _ _ ρ₀ _ => z.All L.Has ∧ ∀ p, V.tree.Has p → L.Has (ρ₀ p)

theorem Fits.in {e : SubE σ} {L : Tree} {p : Pos} {T : VarType} (h : e.Fits L p T) : e.In L := by
  cases e with
  | hide => exact h.elim
  | ren w => exact h.2.all
  | tm V U t ρ₀ ν₀ => exact fun p hp => h.2.2.has hp
  | body z V U t ρ₀ ν₀ => exact ⟨h.2.2.2.1.elim fun _ hz => hz.all, fun p hp => h.2.2.1.has hp⟩

theorem FitsW.in {e : SubE σ} {L : Tree} {p : Pos} {X : VarType} (h : e.FitsW L p X) :
    e.In L := by
  cases e with
  | hide => exact h.elim
  | ren w => exact h.2.all
  | tm V U t ρ₀ ν₀ => exact h.elim
  | body z V U t ρ₀ ν₀ =>
      exact ⟨h.2.1.elim fun _ hz => hz.all, fun p hp =>
        (Tree.sk_modify _ (fun _ => by rfl) _ _).2.has _ (h.2.2.2.2.has hp)⟩

/-- ⭐**An entry and its image along a map of trees** `(ρ, ν)`: an address and the moved address;
    a term entry and the same term moved along some map `(π, μ)`, whose own maps compose to the
    same places and names. -/
inductive Moved (ρ : Pos → Pos) (ν : Root → Name) : SubE σ → SubE σ → Prop
  | hide : Moved ρ ν .hide .hide
  | ren (w : VarSymb) {w' : VarSymb} (hw : w' = w.move ρ ν) : Moved ρ ν (.ren w) (.ren w')
  | tm {V V' : View} {T : VarType} (t : Term σ V T) {ρ₀ ρ₁ π : Pos → Pos} {ν₀ ν₁ μ : Root → Name}
      (M : V.Moves π V' μ) (e : ∀ p, V.tree.Has p → ρ₁ (π p) = ρ (ρ₀ p))
      (en : ∀ r, V.tree.Typed r → ν₁ ⟨π r.pos, μ r⟩ = ν ⟨ρ₀ r.pos, ν₀ r⟩) :
      Moved ρ ν (.tm V T t ρ₀ ν₀) (.tm V' T (t.move M) ρ₁ ν₁)
  | body {z z' : VarSymb} {V V' : View} {T : VarType} (t : Term σ V T) {ρ₀ ρ₁ π : Pos → Pos}
      {ν₀ ν₁ μ : Root → Name} (M : V.Moves π V' μ) (e : ∀ p, V.tree.Has p → ρ₁ (π p) = ρ (ρ₀ p))
      (en : ∀ r, V.tree.Typed r → ν₁ ⟨π r.pos, μ r⟩ = ν ⟨ρ₀ r.pos, ν₀ r⟩)
      (hz : z' = z.move ρ ν) :
      Moved ρ ν (.body z V T t ρ₀ ν₀) (.body z' V' T (t.move M) ρ₁ ν₁)

namespace Moved

variable {ρ : Pos → Pos} {ν : Root → Name}

/-- Only where the entry's positions go matters. -/
theorem congr {e e' : SubE σ} (h : Moved ρ ν e e') {L : Tree} (hi : e.In L) {ρ' : Pos → Pos}
    (hρ : ∀ q, L.Has q → ρ q = ρ' q) : Moved ρ' ν e e' := by
  cases h with
  | hide => exact .hide
  | ren w hw => exact .ren w (hw.trans (VarSymb.move_congr (hi.imp hρ)))
  | tm t M e en =>
      exact .tm t M (fun p hp => (e p hp).trans (hρ _ (hi p hp))) en
  | body t M e en hz =>
      exact .body t M (fun p hp => (e p hp).trans (hρ _ (hi.2 p hp))) en
        (hz.trans (VarSymb.move_congr (hi.1.imp hρ)))

/-- A step into a term entry and into its image. -/
theorem projTm {V V' : View} {T : VarType} (t : Term σ V T) {ρ₀ ρ₁ π : Pos → Pos}
    {ν₀ ν₁ μ : Root → Name} (M : V.Moves π V' μ) (e : ∀ p, V.tree.Has p → ρ₁ (π p) = ρ (ρ₀ p))
    (en : ∀ r, V.tree.Typed r → ν₁ ⟨π r.pos, μ r⟩ = ν ⟨ρ₀ r.pos, ν₀ r⟩) (s : Step) :
    Moved ρ ν (SubE.projTm V ρ₀ ν₀ T t s) (SubE.projTm V' ρ₁ ν₁ T (t.move M) (s.move ρ)) := by
  have e' : ∀ (l : Pos) p, (V.push true).tree.Has p →
      upd ρ₁ V'.new (ρ l) (upd π V.new V'.new p) = ρ (upd ρ₀ V.new l p) := fun l p hp => by
    rcases Tree.has_add hp with rfl | hp
    · rw [upd_self, upd_self, upd_self]
    · rw [upd_ne (V.ne_new hp), upd_ne (V'.ne_new (M.tree.has hp)), upd_ne (V.ne_new hp), e p hp]
  have en' : ∀ (l : Pos) r, (V.push true).tree.Typed r →
      ν₁ ⟨upd π V.new V'.new r.pos, μ r⟩ = ν ⟨upd ρ₀ V.new l r.pos, ν₀ r⟩ := fun l r hr => by
    obtain ⟨hr, hn⟩ := View.typed_push_ne hr
    rw [upd_ne hn, upd_ne hn]
    exact en r hr
  cases t with
  | pair a b =>
      cases s
      · exact .tm a M e en
      · exact .tm b M e en
      · exact .hide
      · exact .hide
  | boxtm a =>
      cases s with
      | box l => exact .tm a (M.push fun h => h) (e' l) (en' l)
      | _ => exact .hide
  | diatm y hy a =>
      cases s with
      | dia l =>
          refine .body a (M.pushW y hy _) (fun p hp => e' l p (View.has_openW hp))
            (fun r hr => en' l r (View.typed_openW hr)) ?_
          rw [VarSymb.move_move', VarSymb.move_move']
          exact VarSymb.move_congr₂ (hy.elim fun _ h => h.1.2.all.imp (e' l))
            (hy.elim fun _ h => en' l _ h.1.2.typed)
      | _ => exact .hide
  | var v hv => cases s <;> exact .hide
  | func f => cases s <;> exact .hide
  | unit => cases s <;> exact .hide

/-- ⭐**A step into corresponding entries**: the step moved. -/
theorem proj {e e' : SubE σ} (h : Moved ρ ν e e') (s : Step) :
    Moved ρ ν (e.proj s) (e'.proj (s.move ρ)) := by
  cases h with
  | hide => exact .hide
  | ren w hw => subst hw; exact .ren _ rfl
  | tm t M e en => exact projTm t M e en s
  | body t M e en _ => exact projTm t M e en s

/-- ⭐**Every address**, when the roots' entries correspond. -/
theorem «at» {θ θ' : Subst σ} {L : Tree} {π : Pos → Pos} {μ : Root → Name}
    (hr : ∀ r, L.Typed r → Moved ρ ν (θ.root r) (θ'.root ⟨π r.pos, μ r⟩))
    (e : ∀ p, L.Has p → π p = ρ p) :
    ∀ {v : VarSymb}, L.Typed v.rt → v.All L.Has → Moved ρ ν (θ.at v) (θ'.at (v.move π μ))
  | .root r, ht, _ => hr r ht
  | .step v s, ht, ha => by
      have := (Moved.at hr e (v := v) ht ha.1).proj s
      change Moved ρ ν ((θ.at v).proj s) ((θ'.at (v.move π μ)).proj (s.move π))
      rwa [Step.move_congr (e _ ha.2)]

/-- A witness entry's image lands on the moved witness. -/
theorem wIdx {e e' : SubE σ} (h : Moved ρ ν e e') {L : Tree} {p : Pos} {X : VarType}
    (hf : e.FitsW L p X) : e'.wIdx = e.wIdx.move ρ ν := by
  cases h with
  | hide => exact hf.elim
  | ren w hw => exact hw
  | tm t M e en => exact hf.elim
  | body t M e en hz => exact hz

/-- ⭐**The terms of corresponding entries**: the image's is the moved term. -/
theorem toTerm {e e' : SubE σ} (h : Moved ρ ν e e') {W W' : View} (M : W.Moves ρ W' ν)
    {T : VarType} (hf : e.Fits W.tree W.focus T) (hf' : e'.Fits W'.tree W'.focus T) :
    Term.move M (e.toTerm W T hf) = e'.toTerm W' T hf' := by
  cases h with
  | hide => exact hf.elim
  | ren w hw =>
      subst hw
      exact Term.move_eta T M w hf
  | tm t N e en =>
      obtain ⟨rfl, h₁, h₂⟩ := hf
      obtain ⟨_, h₁', h₂'⟩ := hf'
      have H := (⟨h₁, h₂⟩ : View.Moves _ _ W _).comp' M
      exact (Term.move_move₂ _ M H (fun _ _ => rfl) (fun _ _ => rfl) t).trans
        (Term.move_move₂ N ⟨h₁', h₂'⟩ H e en t).symm
  | body t N e en _ =>
      obtain ⟨rfl, h₁, h₂, -⟩ := hf
      obtain ⟨_, h₁', h₂', -⟩ := hf'
      have H := (⟨h₁, h₂⟩ : View.Moves _ _ W _).comp' M
      exact (Term.move_move₂ _ M H (fun _ _ => rfl) (fun _ _ => rfl) t).trans
        (Term.move_move₂ N ⟨h₁', h₂'⟩ H e en t).symm

end Moved

end SubE

/-- A typed root's entry uses positions of the target. -/
theorem Subst.Ok.rootIn {θ : Subst σ} {L L' : Tree} (h : θ.Ok L L') {r : Root} (hr : L.Typed r) :
    (θ.root r).In L' := by
  obtain ⟨e, he⟩ := hr
  cases e with
  | decl T => exact (h.decl r T he).in
  | wit X => exact (h.wroot r X he).in

/-! ## Moving commutes with substitution -/

section MoveSubst

variable {θ θ' : Subst σ}

/-- Corresponding entries, up a new branch on both sides. -/
theorem Subst.On.moved_push {π ρ : Pos → Pos} {μ ν : Root → Name} {V W V' W' : View}
    (h : θ.On V W)
    (hr : ∀ r, V.tree.Typed r → SubE.Moved ρ ν (θ.root r) (θ'.root ⟨π r.pos, μ r⟩)) (f : Bool) :
    ∀ r, (V.push f).tree.Typed r → SubE.Moved (upd ρ W.new W'.new) ν (θ.root r)
      (θ'.root ⟨upd π V.new V'.new r.pos, μ r⟩) := fun r hr' => by
  obtain ⟨ht, hn⟩ := View.typed_push_ne hr'
  rw [upd_ne hn]
  exact (hr r ht).congr (h.ok.rootIn ht) fun q hq => (upd_ne (W.ne_new hq)).symm

/-- The two maps, up a new branch on both sides. -/
theorem Subst.On.agree_push {π ρ : Pos → Pos} {V W V' W' : View} (h : θ.On V W) (h' : θ'.On V' W')
    (e : ∀ p, V.tree.Has p → π p = ρ p) (f : Bool) :
    ∀ p, (V.push f).tree.Has p → upd π V.new V'.new p = upd ρ W.new W'.new p := by
  rw [← h.new, ← h'.new]
  exact upd_agree e _

mutual
  theorem Func.move_subst {π ρ : Pos → Pos} {μ ν : Root → Name} {V W V' W' : View}
      (h : θ.On V W) (h' : θ'.On V' W')
      (N : V.Moves π V' μ) (M : W.Moves ρ W' ν) (e : ∀ p, V.tree.Has p → π p = ρ p)
      (hr : ∀ r, V.tree.Typed r → SubE.Moved ρ ν (θ.root r) (θ'.root ⟨π r.pos, μ r⟩)) :
      {n : ℕ} → (g : Func σ V n) →
        Func.move M (Func.subst θ h g) = Func.subst θ' h' (Func.move N g)
    | _, .F _ => rfl
    | _, .eval g t => by
        simp only [Func.move, Func.subst, Func.move_subst h h' N M e hr g,
          Term.move_subst h h' N M e hr t]

  /-- ⭐**Moving commutes with substitution**, when the entries correspond. -/
  theorem Term.move_subst {π ρ : Pos → Pos} {μ ν : Root → Name} {V W V' W' : View}
      (h : θ.On V W) (h' : θ'.On V' W')
      (N : V.Moves π V' μ) (M : W.Moves ρ W' ν) (e : ∀ p, V.tree.Has p → π p = ρ p)
      (hr : ∀ r, V.tree.Typed r → SubE.Moved ρ ν (θ.root r) (θ'.root ⟨π r.pos, μ r⟩)) :
      {T : VarType} → (t : Term σ V T) →
        Term.move M (Term.subst θ h t) = Term.subst θ' h' (Term.move N t)
    | _, .var v hv => (SubE.Moved.at hr e hv.2.typed hv.2.all).toTerm M _ _
    | _, .func f => by simp only [Term.move, Term.subst, Func.move_subst h h' N M e hr f]
    | _, .unit => rfl
    | _, .pair s t => by
        simp only [Term.move, Term.subst, Term.move_subst h h' N M e hr s,
          Term.move_subst h h' N M e hr t]
    | _, .boxtm t => by
        simp only [Term.move, Term.subst]
        exact congrArg _ (Term.move_subst (h.push true) (h'.push true) _ _
          (h.agree_push h' e true) (h.moved_push (V' := V') (W' := W') hr true) t)
    | _, .diatm y hy t => by
        have e₁ := h.agree_push h' e true
        have hr₁ := h.moved_push (V' := V') (W' := W') hr true
        have hw : ((θ.at y).wIdx).move (upd ρ W.new W'.new) ν =
            (θ'.at (y.move (upd π V.new V'.new) μ)).wIdx := hy.elim fun _ hX =>
          ((SubE.Moved.at hr₁ e₁ hX.1.2.typed hX.1.2.all).wIdx
            ((h.push true).ok.fitsW hX.1.2)).symm
        have hy₁ : ∃ X, W.Poss (θ.at y).wIdx X := h.poss hy
        have hy₂ : ∃ X, W'.Poss (((θ.at y).wIdx).move (upd ρ W.new W'.new) ν) X :=
          hy₁.imp fun _ => M.poss
        have hy₃ : ∃ X, V'.Poss (y.move (upd π V.new V'.new) μ) X := hy.imp fun _ => N.poss
        have hy₄ : ∃ X, W'.Poss (θ'.at (y.move (upd π V.new V'.new) μ)).wIdx X := h'.poss hy₃
        have k := (M.pushW _ hy₁ hy₂).trans_le
          ((W'.push true).openW_le_of_eq hw (View.Poss.wit hy₂) (View.Poss.wit hy₄))
        simp only [Term.move, Term.subst]
        refine Term.diatm_congr hw _ _ ?_
        rw [Term.move_mono_both (.refl _) _ _ k (fun _ _ => rfl), Term.mono_self]
        exact Term.move_subst (h.pushW y hy hy₁) (h'.pushW _ hy₃ hy₄) (N.pushW y hy hy₃) k
          (fun p hp => e₁ p (View.has_openW hp)) (fun r hr' => hr₁ r (View.typed_openW hr')) t
end

theorem Rel.move_subst {π ρ : Pos → Pos} {μ ν : Root → Name} {V W V' W' : View}
    (h : θ.On V W) (h' : θ'.On V' W')
    (N : V.Moves π V' μ) (M : W.Moves ρ W' ν) (e : ∀ p, V.tree.Has p → π p = ρ p)
    (hr : ∀ r, V.tree.Typed r → SubE.Moved ρ ν (θ.root r) (θ'.root ⟨π r.pos, μ r⟩)) :
    {n : ℕ} → (g : Rel σ V n) → Rel.move M (Rel.subst θ h g) = Rel.subst θ' h' (Rel.move N g)
  | _, .R _ => rfl
  | _, .eval g t => by
      simp only [Rel.move, Rel.subst, Rel.move_subst h h' N M e hr g,
        Term.move_subst h h' N M e hr t]

/-- A typed root's image is not the target's new slot. -/
theorem Ctx.Moves.ne_slot {π : Pos → Pos} {μ : Root → Name} {Γ Γ' : Ctx} (N : Γ.Moves π Γ' μ)
    {r : Root} (ht : Γ.tree.Typed r) : (⟨π r.pos, μ r⟩ : Root) ≠ ⟨Γ'.focus, .bnd Γ'.sd⟩ :=
  ht.elim fun _ he => Γ'.slots.ne ⟨_, N.view.tree.entry he⟩ _

/-- The source's new slot goes to the target's. -/
theorem Ctx.Moves.slot {π : Pos → Pos} {μ : Root → Name} {Γ Γ' : Ctx} (N : Γ.Moves π Γ' μ) :
    (⟨π Γ.focus, μ ⟨Γ.focus, .bnd Γ.sd⟩⟩ : Root) = ⟨Γ'.focus, .bnd Γ'.sd⟩ := by
  rw [N.view.tree.bnd, N.sd, ← N.view.focus]

/-- A typed root's image is no new slot of the target. -/
theorem Ctx.Moves.ne_slotAt {π : Pos → Pos} {μ : Root → Name} {Γ Γ' : Ctx}
    (N : Γ.Moves π Γ' μ) {r : Root} (ht : Γ.tree.Typed r) (q : Pos) :
    (⟨π r.pos, μ r⟩ : Root) ≠ ⟨q, .bnd Γ'.sd⟩ :=
  ht.elim fun _ he => Γ'.slots.ne ⟨_, N.view.tree.entry he⟩ _

/-- The source's new slot at a walk node goes to the target's. -/
theorem Ctx.Moves.slotAt {π : Pos → Pos} {μ : Root → Name} {Γ Γ' : Ctx} (N : Γ.Moves π Γ' μ)
    {i : ℕ} (hi : i ≤ Γ.past.length) :
    (⟨π (Γ.node i), μ ⟨Γ.node i, .bnd Γ.sd⟩⟩ : Root) = ⟨Γ'.node i, .bnd Γ'.sd⟩ := by
  rw [N.view.tree.bnd, N.sd, N.node hi]

/-- Corresponding entries under a binder at a walk node: the new slots correspond. -/
theorem Subst.OnC.moved_underAt {π ρ : Pos → Pos} {μ ν : Root → Name} {Γ Δ Γ' Δ' : Ctx}
    (h : θ.OnC Γ Δ) (N : Γ.Moves π Γ' μ) (M : Δ.Moves ρ Δ' ν)
    (hr : ∀ r, Γ.tree.Typed r → SubE.Moved ρ ν (θ.root r) (θ'.root ⟨π r.pos, μ r⟩))
    {i : ℕ} (hi : i ≤ Γ.past.length) (T : VarType) : ∀ r, (Γ.bindAt i T).tree.Typed r →
      SubE.Moved ρ ν ((θ.underAt Γ Δ i).root r) ((θ'.underAt Γ' Δ' i).root ⟨π r.pos, μ r⟩) := by
  intro r hr'
  simp only [Subst.underAt]
  by_cases e₀ : r = ⟨Γ.node i, .bnd Γ.sd⟩
  · subst e₀
    rw [Subst.set_self, N.slotAt hi, Subst.set_self]
    refine .ren _ ?_
    simp only [VarSymb.move]
    rw [M.view.tree.bnd, M.sd, M.node (hi.trans h.past.length_le)]
  · have ht := Ctx.typed_bindAt hr' e₀
    rw [Subst.set_ne e₀, Subst.set_ne (N.ne_slotAt ht _)]
    exact hr r ht

/-- Corresponding entries under a binder: the new slots correspond. -/
theorem Subst.OnC.moved_under {π ρ : Pos → Pos} {μ ν : Root → Name} {Γ Δ Γ' Δ' : Ctx}
    (N : Γ.Moves π Γ' μ) (M : Δ.Moves ρ Δ' ν)
    (hr : ∀ r, Γ.tree.Typed r → SubE.Moved ρ ν (θ.root r) (θ'.root ⟨π r.pos, μ r⟩))
    (T : VarType) : ∀ r, (Γ.bind T).tree.Typed r →
      SubE.Moved ρ ν ((θ.under Γ Δ).root r) ((θ'.under Γ' Δ').root ⟨π r.pos, μ r⟩) := by
  intro r hr'
  simp only [Subst.under]
  by_cases e₀ : r = ⟨Γ.focus, .bnd Γ.sd⟩
  · subst e₀
    rw [Subst.set_self, N.slot, Subst.set_self]
    refine .ren _ ?_
    simp only [VarSymb.move]
    rw [M.view.tree.bnd, M.sd, ← M.view.focus]
  · have ht := Ctx.typed_bind hr' e₀
    rw [Subst.set_ne e₀, Subst.set_ne (N.ne_slot ht)]
    exact hr r ht

/-- ⭐⭐**Moving commutes with substitution** in formulas: the source moved along `π`, the target
    along `ρ` (the same map on the source's positions), when every root's entry corresponds to the
    entry of its image. -/
theorem WFF.move_subst {Γ : Ctx} (φ : WFF σ Γ) : ∀ {θ θ' : Subst σ} {Δ Γ' Δ' : Ctx}
    {π ρ : Pos → Pos} {μ ν : Root → Name} (h : θ.OnC Γ Δ) (h' : θ'.OnC Γ' Δ')
    (N : Γ.Moves π Γ' μ) (M : Δ.Moves ρ Δ' ν) (_ : ∀ p, Γ.tree.Has p → π p = ρ p)
    (_ : ∀ r, Γ.tree.Typed r → SubE.Moved ρ ν (θ.root r) (θ'.root ⟨π r.pos, μ r⟩)),
    WFF.move M (WFF.subst θ h φ) = WFF.subst θ' h' (WFF.move N φ) := by
  induction φ with
  | atom r =>
      intro θ θ' Δ Γ' Δ' π ρ μ ν h h' N M e hr
      simp only [WFF.move, WFF.subst, Rel.move_subst h.view h'.view N.view M.view e hr]
  | eq t s =>
      intro θ θ' Δ Γ' Δ' π ρ μ ν h h' N M e hr
      simp only [WFF.move, WFF.subst, Term.move_subst h.view h'.view N.view M.view e hr]
  | top => intros; rfl
  | bot => intros; rfl
  | and φ ψ i₁ i₂ =>
      intro θ θ' Δ Γ' Δ' π ρ μ ν h h' N M e hr
      simp only [WFF.move, WFF.subst, i₁ h h' N M e hr, i₂ h h' N M e hr]
  | or φ ψ i₁ i₂ =>
      intro θ θ' Δ Γ' Δ' π ρ μ ν h h' N M e hr
      simp only [WFF.move, WFF.subst, i₁ h h' N M e hr, i₂ h h' N M e hr]
  | imp φ ψ i₁ i₂ =>
      intro θ θ' Δ Γ' Δ' π ρ μ ν h h' N M e hr
      simp only [WFF.move, WFF.subst, i₁ h h' N M e hr, i₂ h h' N M e hr]
  | allAt i hi T φ ih =>
      intro θ θ' Δ Γ' Δ' π ρ μ ν h h' N M e hr
      simp only [WFF.move, WFF.subst]
      exact congrArg _ (ih (h.bindAt hi T) (h'.bindAt (hi.trans N.length_le) T) (N.bindAt hi T)
        (M.bindAt (hi.trans h.past.length_le) T)
        (fun p hp => e p (Ctx.has_bindAt hp)) (Subst.OnC.moved_underAt h N M hr hi T))
  | exAt i hi T φ ih =>
      intro θ θ' Δ Γ' Δ' π ρ μ ν h h' N M e hr
      simp only [WFF.move, WFF.subst]
      exact congrArg _ (ih (h.bindAt hi T) (h'.bindAt (hi.trans N.length_le) T) (N.bindAt hi T)
        (M.bindAt (hi.trans h.past.length_le) T)
        (fun p hp => e p (Ctx.has_bindAt hp)) (Subst.OnC.moved_underAt h N M hr hi T))
  | box φ ih =>
      intro θ θ' Δ Γ' Δ' π ρ μ ν h h' N M e hr
      simp only [WFF.move, WFF.subst]
      exact congrArg _ (ih h.push h'.push N.push M.push (h.view.agree_push h'.view e false)
        (h.view.moved_push (V' := Γ'.toView) (W' := Δ'.toView) hr false))
  | optx y hy φ ih =>
      intro θ θ' Δ Γ' Δ' π ρ μ ν h h' N M e hr
      have hw : ((θ.at y).wIdx).move ρ ν = (θ'.at (y.move π μ)).wIdx := hy.elim fun _ hX =>
        ((SubE.Moved.at hr e hX.2.typed hX.2.all).wIdx (h.view.ok.fitsW hX.2)).symm
      have hy₁ : ∃ X, Δ.Wit (θ.at y).wIdx X := h.view.wit hy
      have hy₂ : ∃ X, Δ'.Wit (((θ.at y).wIdx).move ρ ν) X := hy₁.imp fun _ => M.view.wit
      have hy₃ : ∃ X, Γ'.Wit (y.move π μ) X := hy.imp fun _ => N.view.wit
      have hy₄ : ∃ X, Δ'.Wit (θ'.at (y.move π μ)).wIdx X := h'.view.wit hy₃
      simp only [WFF.move, WFF.subst]
      refine WFF.optx_congr hw hy₂ hy₄ ?_
      rw [WFF.mono_move]
      exact ih (h.openW y hy hy₁) (h'.openW _ hy₃ hy₄) (N.openW y hy hy₃) _
        (fun p hp => e p (View.has_openW (hy := hy) hp))
        (fun r hr' => hr r (View.typed_openW (hy := hy) hr'))
  | up hh φ ih =>
      intro θ θ' Δ Γ' Δ' π ρ μ ν h h' N M e hr
      simp only [WFF.move, WFF.subst]
      exact congrArg _ (ih _ _ _ _ e hr)

/-- ⭐⭐**Moving commutes with instantiation.** -/
theorem WFF.move_inst {Γ Γ' : Ctx} {ρ : Pos → Pos} {ν : Root → Name} (M : Γ.Moves ρ Γ' ν)
    {T : VarType} (φ : WFF σ (Γ.bind T)) (t : Term σ Γ.toView T) :
    WFF.move M (φ.inst t) = (φ.move (M.bind T)).inst (t.move M.view) := by
  refine WFF.move_subst φ _ _ (M.bind T) M (fun _ _ => rfl) fun r hr => ?_
  simp only [Subst.inst]
  by_cases e₀ : r = ⟨Γ.focus, .bnd Γ.sd⟩
  · subst e₀
    rw [Subst.set_self, M.slot, Subst.set_self]
    exact .tm t M.view (fun _ _ => rfl) (fun _ _ => rfl)
  · rw [Subst.set_ne e₀, Subst.set_ne (M.ne_slot (Ctx.typed_bind hr e₀))]
    exact .ren _ rfl

/-- A moved context's walk node, as a view, moves to the image's. -/
theorem Ctx.Moves.atNode {ρ : Pos → Pos} {ν : Root → Name} {Γ Γ' : Ctx} (M : Γ.Moves ρ Γ' ν)
    {i : ℕ} (hi : i ≤ Γ.past.length) :
    (Γ.toView.at (Γ.node i) (Γ.has_node i)).Moves ρ (Γ'.toView.at (Γ'.node i) (Γ'.has_node i)) ν :=
  ⟨(M.node hi).symm, M.view.tree⟩

/-- ⭐**Moving commutes with instantiation at a walk node.** -/
theorem WFF.move_instAt {Γ Γ' : Ctx} {ρ : Pos → Pos} {ν : Root → Name} (M : Γ.Moves ρ Γ' ν)
    {i : ℕ} (hi : i ≤ Γ.past.length) {T : VarType} (φ : WFF σ (Γ.bindAt i T))
    (t : Term σ (Γ.toView.at (Γ.node i) (Γ.has_node i)) T) :
    WFF.move M (φ.instAt t) = (φ.move (M.bindAt hi T)).instAt (t.move (M.atNode hi)) := by
  refine WFF.move_subst φ _ _ (M.bindAt hi T) M (fun _ _ => rfl) fun r hr => ?_
  simp only [Subst.instAt]
  by_cases e₀ : r = ⟨Γ.node i, .bnd Γ.sd⟩
  · subst e₀
    rw [Subst.set_self, M.slotAt hi, Subst.set_self]
    exact .tm t _ (fun _ _ => rfl) (fun _ _ => rfl)
  · rw [Subst.set_ne e₀, Subst.set_ne (M.ne_slotAt (Ctx.typed_bindAt hr e₀) _)]
    exact .ren _ rfl

theorem Rel.move_move₂ {ρ ρ' ρ'' : Pos → Pos} {ν ν' ν'' : Root → Name} {V V' V'' : View}
    (h : V.Moves ρ V' ν) (h' : V'.Moves ρ' V'' ν') (h'' : V.Moves ρ'' V'' ν'')
    (e : ∀ p, V.tree.Has p → ρ' (ρ p) = ρ'' p)
    (en : ∀ r, V.tree.Typed r → ν' ⟨ρ r.pos, ν r⟩ = ν'' r) :
    {n : ℕ} → (r : Rel σ V n) → Rel.move h' (Rel.move h r) = Rel.move h'' r
  | _, .R _ => rfl
  | _, .eval r t => by
      simp only [Rel.move, Rel.move_move₂ h h' h'' e en r, Term.move_move₂ h h' h'' e en t]

/-- Renamings agree at the new slot of a binder at a walk node. -/
theorem Ctx.Moves.name_agree_bindAt {ρ ρ' ρ'' : Pos → Pos} {ν ν' ν'' : Root → Name}
    {Γ Γ' Γ'' : Ctx} (h : Γ.Moves ρ Γ' ν) (h' : Γ'.Moves ρ' Γ'' ν') (h'' : Γ.Moves ρ'' Γ'' ν'')
    (en : ∀ r, Γ.tree.Typed r → ν' ⟨ρ r.pos, ν r⟩ = ν'' r) (i : ℕ) (T : VarType) :
    ∀ r, (Γ.bindAt i T).tree.Typed r → ν' ⟨ρ r.pos, ν r⟩ = ν'' r := by
  rintro ⟨p, n | d⟩ hr
  · exact en _ (Ctx.typed_bindAt hr (by simp))
  · change ν' ⟨ρ p, ν ⟨p, .bnd d⟩⟩ = ν'' ⟨p, .bnd d⟩
    rw [h.view.tree.bnd, h'.view.tree.bnd, h''.view.tree.bnd]

/-- Renamings agree at the new slot of a binder, since bound slots keep their names. -/
theorem Ctx.Moves.name_agree_bind {ρ ρ' ρ'' : Pos → Pos} {ν ν' ν'' : Root → Name}
    {Γ Γ' Γ'' : Ctx} (h : Γ.Moves ρ Γ' ν) (h' : Γ'.Moves ρ' Γ'' ν') (h'' : Γ.Moves ρ'' Γ'' ν'')
    (en : ∀ r, Γ.tree.Typed r → ν' ⟨ρ r.pos, ν r⟩ = ν'' r) (T : VarType) :
    ∀ r, (Γ.bind T).tree.Typed r → ν' ⟨ρ r.pos, ν r⟩ = ν'' r := by
  rintro ⟨p, n | d⟩ hr
  · exact en _ (Ctx.typed_bind hr (by simp))
  · change ν' ⟨ρ p, ν ⟨p, .bnd d⟩⟩ = ν'' ⟨p, .bnd d⟩
    rw [h.view.tree.bnd, h'.view.tree.bnd, h''.view.tree.bnd]

/-- ⭐**Two maps of trees in turn are one**, in formulas. -/
theorem WFF.move_move₂ {Γ : Ctx} (φ : WFF σ Γ) : ∀ {ρ ρ' ρ'' : Pos → Pos}
    {ν ν' ν'' : Root → Name} {Γ' Γ'' : Ctx}
    (h : Γ.Moves ρ Γ' ν) (h' : Γ'.Moves ρ' Γ'' ν') (h'' : Γ.Moves ρ'' Γ'' ν'')
    (_ : ∀ p, Γ.tree.Has p → ρ' (ρ p) = ρ'' p)
    (_ : ∀ r, Γ.tree.Typed r → ν' ⟨ρ r.pos, ν r⟩ = ν'' r),
    WFF.move h' (WFF.move h φ) = WFF.move h'' φ := by
  induction φ with
  | atom r =>
      intro ρ ρ' ρ'' ν ν' ν'' Γ' Γ'' h h' h'' e en
      simp only [WFF.move, Rel.move_move₂ h.view h'.view h''.view e en]
  | eq t s =>
      intro ρ ρ' ρ'' ν ν' ν'' Γ' Γ'' h h' h'' e en
      simp only [WFF.move, Term.move_move₂ h.view h'.view h''.view e en]
  | top => intros; rfl
  | bot => intros; rfl
  | and φ ψ i₁ i₂ =>
      intro ρ ρ' ρ'' ν ν' ν'' Γ' Γ'' h h' h'' e en
      simp only [WFF.move, i₁ h h' h'' e en, i₂ h h' h'' e en]
  | or φ ψ i₁ i₂ =>
      intro ρ ρ' ρ'' ν ν' ν'' Γ' Γ'' h h' h'' e en
      simp only [WFF.move, i₁ h h' h'' e en, i₂ h h' h'' e en]
  | imp φ ψ i₁ i₂ =>
      intro ρ ρ' ρ'' ν ν' ν'' Γ' Γ'' h h' h'' e en
      simp only [WFF.move, i₁ h h' h'' e en, i₂ h h' h'' e en]
  | allAt i hi T φ ih =>
      intro ρ ρ' ρ'' ν ν' ν'' Γ' Γ'' h h' h'' e en
      simp only [WFF.move]
      exact congrArg _ (ih _ _ _ (fun p hp => e p (Ctx.has_bindAt hp))
        (h.name_agree_bindAt h' h'' en i T))
  | exAt i hi T φ ih =>
      intro ρ ρ' ρ'' ν ν' ν'' Γ' Γ'' h h' h'' e en
      simp only [WFF.move]
      exact congrArg _ (ih _ _ _ (fun p hp => e p (Ctx.has_bindAt hp))
        (h.name_agree_bindAt h' h'' en i T))
  | box φ ih =>
      intro ρ ρ' ρ'' ν ν' ν'' Γ' Γ'' h h' h'' e en
      simp only [WFF.move]
      exact congrArg _ (ih _ _ _ (upd_agree₂ h.view.tree e _) (View.name_agree_push en _))
  | optx y hy φ ih =>
      intro ρ ρ' ρ'' ν ν' ν'' Γ' Γ'' h h' h'' e en
      have ey : (y.move ρ ν).move ρ' ν' = y.move ρ'' ν'' := (y.move_move' _ _ _ _).trans
        (VarSymb.move_congr₂ (hy.elim fun _ h => h.2.all.imp e)
          (hy.elim fun _ h => en _ h.2.typed))
      have hy₁ : ∃ X, Γ'.Wit (y.move ρ ν) X := hy.imp fun _ => h.view.wit
      have hy₂ := hy₁.imp fun _ => h'.view.wit
      have hy₃ : ∃ X, Γ''.Wit (y.move ρ'' ν'') X := hy.imp fun _ => h''.view.wit
      simp only [WFF.move]
      refine WFF.optx_congr ey hy₂ hy₃ ?_
      rw [WFF.mono_move]
      exact ih _ _ _ (fun p hp => e p (View.has_openW (hy := hy) hp))
        (fun r hr => en r (View.typed_openW (hy := hy) hr))
  | up hh φ ih =>
      intro ρ ρ' ρ'' ν ν' ν'' Γ' Γ'' h h' h'' e en
      simp only [WFF.move]
      exact congrArg _ (ih _ _ _ e en)

/-- Only the renaming of the source's roots matters. -/
theorem WFF.move_congr₂ {Γ : Ctx} (φ : WFF σ Γ) {ρ ρ' : Pos → Pos} {ν ν' : Root → Name}
    {Γ' : Ctx} (h : Γ.Moves ρ Γ' ν) (h' : Γ.Moves ρ' Γ' ν')
    (e : ∀ p, Γ.tree.Has p → ρ p = ρ' p) (en : ∀ r, Γ.tree.Typed r → ν r = ν' r) :
    WFF.move h φ = WFF.move h' φ := by
  rw [← WFF.move_move₂ φ h (.of_le (.refl _)) h' e en, WFF.move_id _ _ (.refl _) fun _ _ => rfl,
    WFF.mono_self]

/-! ## A new root, and its image -/

/-- The same address under two renamings that agree at its root. -/
theorem VarSymb.move_congr_name {ρ : Pos → Pos} {ν ν' : Root → Name} :
    ∀ {v : VarSymb}, ν v.rt = ν' v.rt → v.move ρ ν = v.move ρ ν'
  | .root r, e => by
      change ν r = ν' r at e
      simp only [VarSymb.move]
      rw [e]
  | .step v _, e => by simp only [VarSymb.move]; rw [VarSymb.move_congr_name (v := v) e]

/-- Only the renaming of the source's roots matters. -/
theorem Tree.Moves.congr_name {ρ : Pos → Pos} {ν ν' : Root → Name} {L L' : Tree} {bd : ℕ}
    (h : Tree.Moves ρ L L' ν) (hg : L.Good bd) (en : ∀ r, L.Typed r → ν r = ν' r)
    (hb : ∀ p d, ν' ⟨p, .bnd d⟩ = .bnd d) : Tree.Moves ρ L L' ν' where
  layer p ℓ hℓ := (h.layer p ℓ hℓ).imp fun ℓ' ⟨h₁, hm⟩ => ⟨h₁, ⟨fun n e hn => by
      have ht : L.Typed ⟨p, .free n⟩ := ⟨e, by simp only [Tree.entry, hℓ, Option.bind_some, hn]⟩
      rw [← en _ ht]
      exact hm.entries n e hn,
    hm.slots, fun y hy => by
      obtain ⟨hp, X, hX⟩ := hg.opened p ℓ hℓ y hy
      rw [← VarSymb.move_congr_name (en _ hX.typed)]
      exact hm.opened y hy, hm.frozen⟩⟩
  up := h.up
  bnd := hb

/-- The renaming, extended to send the source's new root to the target's. -/
def View.extName (V V' : View) (ν : Root → Name) : Root → Name :=
  fun r => if r = V.newRoot then .free V'.nextName else ν r

theorem View.extName_of_typed {V V' : View} {ν : Root → Name} {r : Root} (hr : V.tree.Typed r) :
    V.extName V' ν r = ν r :=
  if_neg fun (e : r = V.newRoot) => V.not_typed_newRoot (e ▸ hr)

/-- ⭐**A new entry on both sides**: the new root goes to the new root. -/
theorem View.Moves.addEntry {ρ : Pos → Pos} {ν : Root → Name} {V V' : View}
    (h : V.Moves ρ V' ν) (e : Entry) :
    (V.addEntry e).Moves ρ (V'.addEntry e) (V.extName V' ν) := by
  have h' : Tree.Moves ρ V.tree V'.tree (V.extName V' ν) :=
    h.tree.congr_name V.good (fun _ hr => (View.extName_of_typed hr).symm) fun p d => by
      refine (if_neg ?_).trans (h.tree.bnd p d)
      intro e; injection e with _ e; cases e
  have hs := (Tree.sk_modify (Layer.addE e) (fun _ => rfl) V.tree V.focus).2
  have hs' := (Tree.sk_modify (Layer.addE e) (fun _ => rfl) V'.tree V'.focus).1
  refine ⟨h.focus, ⟨fun q ℓ hq => ?_, fun q b hq hb => hs'.arrow (h'.up q b (hs.has q hq)
    (hs.has _ hb)), h'.bnd⟩⟩
  change (V.tree.modify (Layer.addE e) V.focus).at q = some ℓ at hq
  change ∃ ℓ', (V'.tree.modify (Layer.addE e) V'.focus).at (ρ q) = some ℓ' ∧ _
  rw [Tree.at_modify] at hq ⊢
  by_cases eq : q = V.focus
  · subst eq
    rw [if_pos rfl] at hq
    rw [← h.focus, if_pos rfl]
    obtain ⟨ℓ₀, hℓ₀⟩ := V.here
    rw [hℓ₀] at hq
    cases hq
    obtain ⟨ℓ', hℓ', hm⟩ := h'.layer _ ℓ₀ hℓ₀
    rw [← h.focus] at hℓ'
    rw [hℓ']
    refine ⟨_, rfl, ⟨fun n e' hn => ?_, hm.slots, hm.opened, hm.frozen⟩⟩
    simp only [Layer.addE] at hn ⊢
    by_cases hn' : n < ℓ₀.entries.length
    · rw [List.getElem?_append_left hn'] at hn
      obtain ⟨m, hm₁, hm₂⟩ := hm.entries n e' hn
      exact ⟨m, hm₁, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hm₂).1, hm₂]⟩
    · have hle := Nat.le_of_not_lt hn'
      rw [List.getElem?_append_right hle] at hn
      obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.mp hn
      have e₀ : n = ℓ₀.entries.length := by
        simp only [List.length_singleton] at hlt
        omega
      subst e₀
      rw [Nat.sub_self] at hn
      cases hn
      refine ⟨ℓ'.entries.length, ?_, ?_⟩
      · rw [View.extName, if_pos (by rw [View.newRoot, View.nextName_eq hℓ₀]),
          View.nextName_eq hℓ']
      · rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
        rfl
  · rw [if_neg eq] at hq
    obtain ⟨ℓ', hℓ', hm⟩ := h'.layer q ℓ hq
    split_ifs with e'
    · rw [← e', hℓ']
      exact ⟨_, rfl, hm.trans_le (ℓ'.le_addE e)⟩
    · exact ⟨ℓ', hℓ', hm⟩

theorem Ctx.Moves.addEntry {ρ : Pos → Pos} {ν : Root → Name} {Γ Γ' : Ctx}
    (h : Γ.Moves ρ Γ' ν) (e : Entry) :
    (Γ.addEntry e).Moves ρ (Γ'.addEntry e) (Γ.toView.extName Γ'.toView ν) :=
  ⟨h.view.addEntry e, by rw [Ctx.sd_addEntry, Ctx.sd_addEntry, h.sd], h.past⟩

/-- The new root is not a root of a binder's context. -/
theorem Ctx.ne_newRoot_of_bind {Γ : Ctx} {T : VarType} {r : Root} (hr : (Γ.bind T).tree.Typed r) :
    r ≠ Γ.toView.newRoot := by
  rintro rfl
  exact Γ.toView.not_typed_newRoot (Ctx.typed_bind hr fun e => by injection e with _ e; cases e)

/-- ⭐⭐**Moving commutes with opening a binder at a fresh root**, along a map that sends the new
    root to the new root. -/
theorem WFF.move_instFresh {Γ Γ' : Ctx} {ρ : Pos → Pos} {ν : Root → Name} (M : Γ.Moves ρ Γ' ν)
    {T : VarType} (φ : WFF σ (Γ.bind T)) :
    WFF.move (M.addEntry (.decl T)) φ.instFresh = (φ.move (M.bind T)).instFresh := by
  unfold WFF.instFresh
  rw [WFF.move_inst, WFF.move_mono, WFF.mono_move, Term.move_eta]
  congr 1
  · refine WFF.move_congr₂ φ _ _ (fun _ _ => rfl) fun r hr => ?_
    exact if_neg (Ctx.ne_newRoot_of_bind hr)
  · refine Term.eta_congr T ?_ _ _
    change VarSymb.root ⟨ρ Γ.focus, Γ.toView.extName Γ'.toView ν Γ.toView.newRoot⟩ =
      VarSymb.root Γ'.toView.newRoot
    rw [View.extName, if_pos rfl, ← M.view.focus]

/-- ⭐**A new entry at a walk node on both sides**: the new root goes to the new root. -/
theorem Ctx.Moves.addEntryAt {ρ : Pos → Pos} {ν : Root → Name} {Γ Γ' : Ctx}
    (h : Γ.Moves ρ Γ' ν) {i : ℕ} (hi : i ≤ Γ.past.length) (e : Entry) :
    (Γ.addEntryAt i e).Moves ρ (Γ'.addEntryAt i e)
      ((Γ.toView.at (Γ.node i) (Γ.has_node i)).extName
        (Γ'.toView.at (Γ'.node i) (Γ'.has_node i)) ν) :=
  ⟨⟨h.view.focus, ((h.atNode hi).addEntry e).tree⟩,
    by rw [Ctx.sd_addEntryAt, Ctx.sd_addEntryAt, h.sd], h.past⟩

/-- The new root of a walk node is not a root of a binder's context there. -/
theorem Ctx.ne_newRoot_of_bindAt {Γ : Ctx} {i : ℕ} {T : VarType} {r : Root}
    (hr : (Γ.bindAt i T).tree.Typed r) : r ≠ (Γ.toView.at (Γ.node i) (Γ.has_node i)).newRoot := by
  rintro rfl
  exact (Γ.toView.at (Γ.node i) (Γ.has_node i)).not_typed_newRoot
    (Ctx.typed_bindAt hr fun e => by injection e with _ e; cases e)

/-- ⭐**Moving commutes with opening a walk-node binder at a fresh root.** -/
theorem WFF.move_instFreshAt {Γ Γ' : Ctx} {ρ : Pos → Pos} {ν : Root → Name}
    (M : Γ.Moves ρ Γ' ν) {i : ℕ} (hi : i ≤ Γ.past.length) {T : VarType}
    (φ : WFF σ (Γ.bindAt i T)) :
    WFF.move (M.addEntryAt hi (.decl T)) φ.instFreshAt = (φ.move (M.bindAt hi T)).instFreshAt := by
  unfold WFF.instFreshAt
  refine (WFF.move_instAt (M.addEntryAt hi (.decl T)) hi _ _).trans ?_
  rw [WFF.move_mono, WFF.mono_move, Term.move_eta]
  congr 1
  · refine WFF.move_congr₂ φ _ _ (fun _ _ => rfl) fun r hr => ?_
    exact if_neg (Ctx.ne_newRoot_of_bindAt hr)
  · refine Term.eta_congr T ?_ _ _
    change VarSymb.root ⟨ρ (Γ.node i), (Γ.toView.at (Γ.node i) (Γ.has_node i)).extName
        (Γ'.toView.at (Γ'.node i) (Γ'.has_node i)) ν
          (Γ.toView.at (Γ.node i) (Γ.has_node i)).newRoot⟩ =
      VarSymb.root (Γ'.toView.at (Γ'.node i) (Γ'.has_node i)).newRoot
    rw [View.extName, if_pos rfl, M.node hi]
    rfl

/-- Only the renaming of the source's roots matters, in terms. -/
theorem Term.move_congr₂ {V V' : View} {ρ ρ' : Pos → Pos} {ν ν' : Root → Name}
    (h : V.Moves ρ V' ν) (h' : V.Moves ρ' V' ν')
    (e : ∀ p, V.tree.Has p → ρ p = ρ' p) (en : ∀ r, V.tree.Typed r → ν r = ν' r) {T : VarType}
    (t : Term σ V T) : Term.move h t = Term.move h' t := by
  rw [← Term.move_move₂ h (.of_le (.refl _)) h' e en, Term.move_le _ (.refl _), Term.mono_self]

end MoveSubst

end V13
