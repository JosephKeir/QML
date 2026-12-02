import QML.QML_v12m_ProofSubst
import QML.QML_v12m_FlatCtx

/-!
# QML v12m — B's arrow model: syntax

The canonical model for B (`docs/v12-arrow-canonical.md`) is built from worlds whose contexts
consist of **their own variables only**: the `n`-th variable declared is `free n`, and the types
are a list, newest first (`ctxOf`).  Nothing of another world appears in a world's context; worlds
are linked by **arrows**, which translate the source's `□` view into the target's variables.

An item of the `□` view is `u.box` for a reachable `u : □A`.  In a context of own variables a
reachable address is a root followed by projections (`reach_ppath`), so the items of one root `r`
are the `□`-components of its type.  An arrow sends them all to **one** variable `z` of the
target, of the type `r`'s type has with each `□A` component replaced by its box contents and every
other leaf by `𝟙` (`VarType.bc`), and the item `r.q.box` to the address `itemAt z r.q` in it
(`arrowS`, well typed by `ref_item`).  So an arrow is an index map on roots.  A `◇_x` arrow,
towards a world in the extent of `x`, also sends `x.dia` to a variable holding `x`'s content
(`arrowXS`).

Without T, `itemAt z r.q` is `z.q`.  Under T the projection `here` makes `r.here.q.box` an item
too, so a `□A` component's box contents are `A × bc A` and `itemAt` encodes the path
(`encPath`, `itemTail`; `docs/v12-arrow-canonical.md` §9.2).  The construction needs 4 off
(`ModalSys.NoFour`): views then show exactly the `box` items (and `x.dia`).
-/


namespace V12M

/-- What the arrow construction, and with it B's completeness, needs
    (`docs/v12-arrow-canonical.md` §9): 4 off, so a view shows `u.box` (and `x.dia`) and never
    `keep`.  Under T a reachable address may also pass through the projection `here`, which
    `VarType.bc` and the arrows account for.

    And the strong forms coherent (`ModalSys.WCoh`): with strong B's witnessed ways home
    (`BStrongW`), T comes in its strong form, which the model law gives it
    (`Model.posRet_of_posBack`; docs §11.23, build steps 3 and 6). -/
class ModalSys.FourOff [ModalSys] : Prop extends ModalSys.WCoh where
  noFour : ModalSys.Four = false

instance ModalSys.KeepOff.ofFourOff [ModalSys] [ModalSys.FourOff] : ModalSys.KeepOff :=
  ⟨ModalSys.keepOpt_false_of_noFour ModalSys.FourOff.noFour⟩

/-- `FourOff` with 5 off as well: B's network, whose arrows come in pairs and have no side
    arrows.  K5's network has 5 on (`docs/v12-modal-extensions.md`, "K5 and KD5, step 4"); the
    canonical data `BData` asks only `FourOff`. -/
class ModalSys.NoFour [ModalSys] : Prop extends ModalSys.FourOff where
  noFive : ModalSys.Five = false

variable [ModalSys]

theorem ModalSys.NoFour.absurdFive [ModalSys.NoFour] (hV : ModalSys.Five = true) : False := by
  rw [ModalSys.NoFour.noFive] at hV
  cases hV

theorem ModalSys.FourOff.keepOnly [ModalSys.FourOff] : ModalSys.keepOnly = false := by
  simp [ModalSys.keepOnly, ModalSys.FourOff.noFour]

/-- ⭐**4 off, and nothing else**: what B's abstraction (`BAbs`) and OB's network need.  Unlike
    `FourOff` it assumes nothing about `Opt` (`FourOff` extends `WCoh`, hence `NoOpt`), so it is
    consistent with `⇑` in force (docs §12.94). -/
class ModalSys.FourFalse [ModalSys] : Prop where
  noFour : ModalSys.Four = false

instance (priority := low) ModalSys.FourFalse.ofFourOff [ModalSys.FourOff] :
    ModalSys.FourFalse :=
  ⟨ModalSys.FourOff.noFour⟩

theorem ModalSys.FourFalse.keepOnly [ModalSys.FourFalse] : ModalSys.keepOnly = false := by
  simp [ModalSys.keepOnly, ModalSys.FourFalse.noFour]

instance (priority := low) ModalSys.KeepOff.ofFourFalse [ModalSys.FourFalse] :
    ModalSys.KeepOff :=
  ⟨ModalSys.keepOpt_false_of_noFour ModalSys.FourFalse.noFour⟩

/-! ## Addresses as paths -/

namespace VarSymb

omit [ModalSys]

theorem reroot_eq : ∀ (u : VarSymb) (r : Root), u.reroot r = (VarSymb.root r).ext u.path
  | .root _, _ => rfl
  | .step u s, r => by
      change VarSymb.step (u.reroot r) s = (VarSymb.root r).ext (u.path ++ [s])
      rw [ext_step, reroot_eq u r]

theorem reroot_rt : ∀ (u : VarSymb) (r : Root), (u.reroot r).rt = r
  | .root _, _ => rfl
  | .step u _, r => reroot_rt u r

theorem reroot_path : ∀ (u : VarSymb) (r : Root), (u.reroot r).path = u.path
  | .root _, _ => rfl
  | .step u s, r => by
      change (u.reroot r).path ++ [s] = u.path ++ [s]
      rw [reroot_path u r]

end VarSymb

/-- A path of projections: `fst`, `snd`, and under T `here`. -/
def PPath (p : List Step) : Prop := ∀ s ∈ p, s.isStruct = true

omit [ModalSys] in
theorem PPath.box_not_mem {p : List Step} (h : PPath p) : Step.box ∉ p := fun hm =>
  absurd (h _ hm) (by decide)

omit [ModalSys] in
theorem PPath.dia_not_mem {p : List Step} (h : PPath p) : Step.dia ∉ p := fun hm =>
  absurd (h _ hm) (by decide)

omit [ModalSys] in
theorem PPath.append {p q : List Step} (hp : PPath p) (hq : PPath q) : PPath (p ++ q) :=
  fun s hs => (List.mem_append.mp hs).elim (hp s) (hq s)

namespace BArrow

/-! ## Contexts of own variables -/

/-- The declarations of variables of types `l`, newest first: the `n`-th declared is `free n`. -/
def decls : List VarType → List (ℕ × VarType)
  | [] => []
  | A :: l => (l.length, A) :: decls l

/-- ⭐**The context of a node** whose roots have the types `l`, newest first: the `n`-th declared
    is `free n`, except that a root `W` marks is a **witness** whose content has its entry's type
    (`CtxExpr.witAt`, docs §12.57 (P1)): a possible object of the parent read along the arrow in,
    only its content visible.  Marks are fixed at a node's birth, so later roots are unmarked. -/
def ctxOfW (W : ℕ → Bool) : List VarType → Ctx
  | [] => Ctx.empty
  | A :: l => bif W l.length then (ctxOfW W l).addWit l.length A
      else (ctxOfW W l).insert (.free l.length) A

/-- A world's context is a root context: no home (`⇑`, docs §12.65). -/
theorem ctxOfW_home (W : ℕ → Bool) : ∀ l : List VarType, (ctxOfW W l).home = none
  | [] => rfl
  | A :: l => by
      simp only [ctxOfW]
      cases W l.length <;> exact ctxOfW_home W l

theorem ctxOfW_linked (W : ℕ → Bool) : ∀ l : List VarType, (ctxOfW W l).linked = false
  | [] => rfl
  | A :: l => by
      simp only [ctxOfW]
      cases W l.length <;> exact ctxOfW_linked W l

/-- ⭐The context of a world whose own variables have the types `l`, newest first: no marks. -/
abbrev ctxOf (l : List VarType) : Ctx := ctxOfW (fun _ => false) l

theorem ctxOf_cons (A : VarType) (l : List VarType) :
    ctxOf (A :: l) = (ctxOf l).insert (.free l.length) A := rfl

theorem ctxOf_nil : ctxOf [] = Ctx.empty := rfl

/-- Only roots are declared, and only free ones. -/
theorem ctxOf_decl : ∀ {l : List VarType} {v : VarSymb} {T : VarType}, ctxOf l v = some T →
    ∃ r, v = .root (.free r)
  | [], _, _, h => nomatch h
  | A :: l, v, T, h => by
      rw [ctxOf_cons] at h
      simp only [Ctx.insert] at h
      split_ifs at h with hv
      · exact ⟨_, hv⟩
      · exact ctxOf_decl h

theorem ctxOf_root : ∀ (l : List VarType) (r : ℕ), ctxOf l (.root (.free r)) = l.reverse[r]?
  | [], _ => rfl
  | A :: l, r => by
      rw [ctxOf_cons]
      simp only [Ctx.insert, VarSymb.root.injEq, Root.free.injEq, List.reverse_cons,
        VarSymb.rt]
      split_ifs with hr
      · subst hr
        rw [List.getElem?_append_right (Nat.le_of_eq List.length_reverse),
          List.length_reverse, Nat.sub_self]
        rfl
      · rw [ctxOf_root l r]
        by_cases hlt : r < l.length
        · rw [List.getElem?_append_left (by rw [List.length_reverse]; exact hlt)]
        · rw [List.getElem?_eq_none (by rw [List.length_reverse]; omega),
            List.getElem?_append_right (by rw [List.length_reverse]; omega)]
          simp only [List.length_reverse, List.getElem?_singleton]
          rw [if_neg (by omega)]

/-- A context of declarations has no witnesses. -/
theorem ctxOf_wit : ∀ (l : List VarType) (y : VarSymb), (ctxOf l).wit y = none
  | [], _ => rfl
  | A :: l, y => by
      rw [ctxOf_cons, Ctx.insert_wit, ctxOf_wit l y]
      exact ite_self none

/-- An environment over a context of declarations has no witness to respect. -/
macro_rules
  | `(tactic| opened_triv) => `(tactic| (intro _ _ h _; rw [BArrow.ctxOf_wit] at h; cases h))

/-- Nor has one over a presented context with `Opt` off. -/
macro_rules
  | `(tactic| opened_triv) =>
    `(tactic| (intro _ _ h _; rw [Ctx.Presented.wit_none ModalSys.NoOpt.noOpt] at h; cases h))

/-- A context of declarations has no witnesses (`nowit_at`). -/
macro_rules
  | `(tactic| nowit_at $h:ident) => `(tactic| (rw [BArrow.ctxOf_wit] at $h:ident; cases $h:ident))

theorem ctxOf_fresh {l : List VarType} {n : ℕ} (h : l.length ≤ n) :
    (ctxOf l).RootFresh (.free n) := by
  refine ⟨fun v hv => ?_, fun y _ => ctxOf_wit l y⟩
  cases hc : ctxOf l v with
  | none => rfl
  | some T =>
      obtain ⟨r, rfl⟩ := ctxOf_decl hc
      cases hv
      rw [ctxOf_root, List.getElem?_eq_none (by simpa using h)] at hc
      cases hc

/-- The context of a world language is presented: each own variable is declared with a name the
    ones before it do not use (`ctxOf_fresh`). -/
instance presented_ctxOf : ∀ l : List VarType, (ctxOf l).Presented
  | [] => inferInstanceAs Ctx.empty.Presented
  | A :: l => (presented_ctxOf l).insertFree l.length (ctxOf_fresh le_rfl) A

/-- Declaring more variables, newer ones in front. -/
theorem ctxOf_le_append : ∀ (l' l : List VarType), (ctxOf l).Le (ctxOf (l' ++ l))
  | [], l => Ctx.Le.refl _
  | A :: l', l => by
      refine (ctxOf_le_append l' l).trans ?_
      change (ctxOf (l' ++ l)).Le (ctxOf (A :: (l' ++ l)))
      rw [ctxOf_cons]
      exact Ctx.le_insert (ctxOf_fresh le_rfl).rf A

/-- The type of the `r`-th variable. -/
def rootTy (l : List VarType) (r : ℕ) : VarType := l.reverse.getD r .VTypeOne

theorem ctxOf_root_lt {l : List VarType} {r : ℕ} (h : r < l.length) :
    ctxOf l (.root (.free r)) = some (rootTy l r) := by
  rw [ctxOf_root, rootTy, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by simpa using h)]
  rfl

/-! ## Node contexts with witness roots -/

section CtxOfW

variable {W : ℕ → Bool}

theorem ctxOfW_nil : ctxOfW W [] = Ctx.empty := rfl

theorem ctxOfW_cons_var {A : VarType} {l : List VarType} (h : W l.length = false) :
    ctxOfW W (A :: l) = (ctxOfW W l).insert (.free l.length) A := by
  rw [ctxOfW, h]; rfl

theorem ctxOfW_cons_wit {A : VarType} {l : List VarType} (h : W l.length = true) :
    ctxOfW W (A :: l) = (ctxOfW W l).addWit l.length A := by
  rw [ctxOfW, h]; rfl

/-- Only roots are declared, only free ones, and only unmarked ones within the list. -/
theorem ctxOfW_decl : ∀ {l : List VarType} {v : VarSymb} {T : VarType}, ctxOfW W l v = some T →
    ∃ r, v = .root (.free r) ∧ W r = false ∧ r < l.length
  | [], _, _, h => nomatch h
  | A :: l, v, T, h => by
      cases hw : W l.length
      · rw [ctxOfW_cons_var hw] at h
        simp only [Ctx.insert] at h
        split_ifs at h with hv
        · exact ⟨_, hv, hw, by simp only [List.length_cons]; omega⟩
        · obtain ⟨r, hr, hW, hlt⟩ := ctxOfW_decl h
          exact ⟨r, hr, hW, by simp only [List.length_cons]; omega⟩
      · rw [ctxOfW_cons_wit hw] at h
        obtain ⟨r, hr, hW, hlt⟩ := ctxOfW_decl (l := l) (Ctx.addWit_ty_some h)
        exact ⟨r, hr, hW, by simp only [List.length_cons]; omega⟩

theorem ctxOfW_root : ∀ (l : List VarType) (r : ℕ),
    ctxOfW W l (.root (.free r)) = bif W r then none else l.reverse[r]?
  | [], r => by cases W r <;> rfl
  | A :: l, r => by
      cases hw : W l.length
      · rw [ctxOfW_cons_var hw]
        simp only [Ctx.insert, VarSymb.root.injEq, Root.free.injEq, List.reverse_cons,
          VarSymb.rt]
        split_ifs with hr
        · subst hr
          rw [hw, cond_false, List.getElem?_append_right (Nat.le_of_eq List.length_reverse),
            List.length_reverse, Nat.sub_self]
          rfl
        · rw [ctxOfW_root l r]
          cases W r
          · by_cases hlt : r < l.length
            · simp only [cond_false]
              rw [List.getElem?_append_left (by rw [List.length_reverse]; exact hlt)]
            · simp only [cond_false]
              rw [List.getElem?_eq_none (by rw [List.length_reverse]; omega),
                List.getElem?_append_right (by rw [List.length_reverse]; omega)]
              simp only [List.length_reverse, List.getElem?_singleton]
              rw [if_neg (by omega)]
          · rfl
      · rw [ctxOfW_cons_wit hw]
        by_cases hr : r = l.length
        · subst hr
          rw [Ctx.addWit_apply, if_pos (show (VarSymb.root (.free l.length)).rt = .free l.length
            from rfl), hw]; rfl
        · rw [Ctx.addWit_ty_ne (v := .root (.free r)) (fun he => hr (Root.free.inj he)),
            ctxOfW_root l r]
          cases W r
          · by_cases hlt : r < l.length
            · simp only [cond_false, List.reverse_cons]
              rw [List.getElem?_append_left (by rw [List.length_reverse]; exact hlt)]
            · simp only [cond_false, List.reverse_cons]
              rw [List.getElem?_eq_none (by rw [List.length_reverse]; omega),
                List.getElem?_append_right (by rw [List.length_reverse]; omega)]
              simp only [List.length_reverse, List.getElem?_singleton]
              rw [if_neg (by omega)]
          · rfl

/-- The witnesses: the marked roots of the list, with arrow witnesses in force. -/
theorem ctxOfW_wit_spec : ∀ {l : List VarType} {y : VarSymb} {X : VarType},
    (ctxOfW W l).wit y = some X → ModalSys.Opt = true ∧ ModalSys.keepOpt = false ∧
      ∃ r, y = .root (.free r) ∧ W r = true ∧ l.reverse[r]? = some X
  | [], _, _, h => nomatch h
  | A :: l, y, X, h => by
      have old : ∀ r, r < l.length → l.reverse[r]? = (A :: l).reverse[r]? := fun r hlt => by
        rw [List.reverse_cons, List.getElem?_append_left (by rw [List.length_reverse]; exact hlt)]
      cases hw : W l.length
      · rw [ctxOfW_cons_var hw] at h
        obtain ⟨hO, hk, r, rfl, hW, hr⟩ := ctxOfW_wit_spec (l := l) (Ctx.insert_wit_some h)
        have hlt : r < l.length := by
          by_contra hge
          rw [List.getElem?_eq_none (by rw [List.length_reverse]; omega)] at hr
          cases hr
        exact ⟨hO, hk, r, rfl, hW, by rw [← old r hlt]; exact hr⟩
      · rw [ctxOfW_cons_wit hw] at h
        rcases Ctx.addWit_wit h with h' | ⟨rfl, rfl⟩
        · obtain ⟨hO, hk, r, rfl, hW, hr⟩ := ctxOfW_wit_spec (l := l) h'
          have hlt : r < l.length := by
            by_contra hge
            rw [List.getElem?_eq_none (by rw [List.length_reverse]; omega)] at hr
            cases hr
          exact ⟨hO, hk, r, rfl, hW, by rw [← old r hlt]; exact hr⟩
        · change (if _ then _ else _) = _ at h
          split_ifs at h with h₁ hc
          · refine ⟨hc.1, hc.2.1, l.length, rfl, hw, ?_⟩
            rw [List.reverse_cons, List.getElem?_append_right (Nat.le_of_eq List.length_reverse),
              List.length_reverse, Nat.sub_self]
            rfl
          all_goals first | cases h | exact absurd rfl h₁

theorem ctxOfW_fresh {l : List VarType} {n : ℕ} (h : l.length ≤ n) :
    (ctxOfW W l).RootFresh (.free n) := by
  refine ⟨fun v hv => ?_, fun y hy => ?_⟩
  · cases hc : ctxOfW W l v with
    | none => rfl
    | some T =>
        obtain ⟨r, rfl, -, hlt⟩ := ctxOfW_decl hc
        cases hv
        omega
  · cases hc : (ctxOfW W l).wit y with
    | none => rfl
    | some X =>
        obtain ⟨-, -, r, rfl, -, hr⟩ := ctxOfW_wit_spec hc
        cases hy
        rw [List.getElem?_eq_none (by simpa using h)] at hr
        cases hr

/-- ⭐**A node context is presented**: each root declared, or made a witness, with a name the
    ones before it do not use. -/
instance presented_ctxOfW : ∀ l : List VarType, (ctxOfW W l).Presented
  | [] => inferInstanceAs Ctx.empty.Presented
  | A :: l => by
      cases hw : W l.length
      · rw [ctxOfW_cons_var hw]
        exact (presented_ctxOfW l).insertFree l.length (ctxOfW_fresh le_rfl) A
      · rw [ctxOfW_cons_wit hw]
        exact (presented_ctxOfW l).witAt l.length (ctxOfW_fresh le_rfl) A

/-- Declaring more roots, newer ones in front. -/
theorem ctxOfW_le_append : ∀ (l' l : List VarType), (ctxOfW W l).Le (ctxOfW W (l' ++ l))
  | [], l => Ctx.Le.refl _
  | A :: l', l => by
      refine (ctxOfW_le_append l' l).trans ?_
      change (ctxOfW W (l' ++ l)).Le (ctxOfW W (A :: (l' ++ l)))
      cases hw : W (l' ++ l).length
      · rw [ctxOfW_cons_var hw]
        exact Ctx.le_insert (ctxOfW_fresh le_rfl).rf A
      · rw [ctxOfW_cons_wit hw]
        exact Ctx.le_addWit (ctxOfW_fresh le_rfl) A

end CtxOfW

/-! ## Node contexts as flat contexts -/

instance ctxOfW_flat {W : ℕ → Bool} (l : List VarType) : (ctxOfW W l).Flat :=
  ⟨fun _ _ h => by obtain ⟨r, hr, -⟩ := ctxOfW_decl h; exact ⟨r, hr⟩,
    fun _ _ h => by obtain ⟨-, -, r, hr, -⟩ := ctxOfW_wit_spec h; exact ⟨r, hr⟩,
    (fun _ _ h => by
      obtain ⟨-, -, r, rfl, hW, -⟩ := ctxOfW_wit_spec h
      cases hc : ctxOfW W l (.root (.free r)) with
      | none => rfl
      | some T =>
          obtain ⟨r', he, hW', -⟩ := ctxOfW_decl hc
          simp only [VarSymb.root.injEq, Root.free.injEq] at he
          subst he
          rw [hW] at hW'
          cases hW'),
    ctxOfW_home W l⟩

theorem ctxOfW_upTo_length {W : ℕ → Bool} (l : List VarType) :
    (ctxOfW W l).upTo l.length = ctxOfW W l := by
  refine Ctx.upTo_eq_self ?_ ?_ (ctxOfW_home W l) (ctxOfW_linked W l)
  · intro v hv
    cases hc : ctxOfW W l v with
    | none => rfl
    | some T =>
        obtain ⟨r, rfl, -, hlt⟩ := ctxOfW_decl hc
        exact absurd hlt hv
  · intro y hy
    cases hc : (ctxOfW W l).wit y with
    | none => rfl
    | some X =>
        obtain ⟨-, -, r, rfl, -, hr⟩ := ctxOfW_wit_spec hc
        refine absurd ?_ hy
        change r < l.length
        by_contra hge
        rw [List.getElem?_eq_none (by rw [List.length_reverse]; omega)] at hr
        cases hr

/-- ⭐**A suffix's context is the initial part of its length.** -/
theorem ctxOfW_upTo_suffix {W : ℕ → Bool} {cl l : List VarType} (h : cl <:+ l) :
    (ctxOfW W l).upTo cl.length = ctxOfW W cl := by
  obtain ⟨e, rfl⟩ := h
  induction e with
  | nil => exact ctxOfW_upTo_length cl
  | cons A e ih =>
      have hm : cl.length ≤ (e ++ cl).length := by rw [List.length_append]; omega
      change (ctxOfW W (A :: (e ++ cl))).upTo cl.length = _
      cases hw : W (e ++ cl).length
      · rw [ctxOfW_cons_var hw, Ctx.upTo_insert_ge hm, ih]
      · rw [ctxOfW_cons_wit hw, Ctx.upTo_addWit_ge hm, ih]

theorem ctxOf_upTo_suffix {cl l : List VarType} (h : cl <:+ l) :
    (ctxOf l).upTo cl.length = ctxOf cl :=
  ctxOfW_upTo_suffix h

theorem lt_of_ctxOf_isSome {l : List VarType} {r : ℕ}
    (h : (ctxOf l (.root (.free r))).isSome) : r < l.length := by
  by_contra hge
  rw [ctxOf_root, List.getElem?_eq_none (by rw [List.length_reverse]; omega)] at h
  cases h

/-! ## Reachable addresses are projection paths -/

/-- In a context of own variables a reachable address is a declared root followed by projections
    (under T possibly `here`). -/
theorem reach_ppath {l : List VarType} :
    ∀ {v : VarSymb} {T : VarType}, (ctxOf l).ref v = some T →
      PPath v.path ∧ ∃ r, v.rt = .free r
  | .root r, T, h => by
      obtain ⟨r', hr'⟩ := ctxOf_decl h
      cases hr'
      exact ⟨(fun _ hs => nomatch hs), _, rfl⟩
  | .step v s, T, h => by
      simp only [Ctx.ref] at h
      split_ifs at h with hs
      · cases hU : (ctxOf l).ref v with
        | none => rw [hU] at h; cases h
        | some U =>
            obtain ⟨hp, hr⟩ := reach_ppath hU
            refine ⟨?_, hr⟩
            change PPath (v.path ++ [s])
            refine hp.append fun s' hs' => ?_
            rw [List.mem_singleton.mp hs']
            exact hs
      · obtain ⟨r, hr⟩ := ctxOf_decl h
        cases hr

/-! ## Box contents -/

/-! ## Where an item lands -/

/-- A projection step, read in the `bc` type: under T, `here` is the second component of a `□`
    component's box contents. -/
def encStep (s : Step) : Step :=
  if ModalSys.T then (match s with | .here => .snd | s => s) else s

/-- A projection path, read in the `bc` type. -/
def encPath (p : List Step) : List Step := p.map encStep

/-- The last step to an item's image: under T the box contents are the first component. -/
def itemTail : List Step := if ModalSys.T then [.fst] else []

/-- ⭐Where an address of the `□` view lands, relative to its root's image: the projections up to
    the first `box` encoded, the `box` replaced by `itemTail`, the rest kept. -/
def itemPath : List Step → List Step
  | [] => []
  | .box :: p => itemTail ++ p
  | s :: p => encStep s :: itemPath p

theorem encStep_noT (hT : ModalSys.T = false) (s : Step) : encStep s = s := by
  simp [encStep, hT]

theorem encPath_noT (hT : ModalSys.T = false) (p : List Step) : encPath p = p := by
  rw [encPath, show encStep = id from funext (encStep_noT hT), List.map_id]

theorem itemTail_noT (hT : ModalSys.T = false) : itemTail = [] := by
  simp [itemTail, hT]

theorem itemPath_cons {s : Step} (hs : s ≠ .box) (p : List Step) :
    itemPath (s :: p) = encStep s :: itemPath p := by
  cases s <;> first | rfl | exact absurd rfl hs

theorem itemPath_append_ppath : ∀ {q : List Step}, PPath q → ∀ r : List Step,
    itemPath (q ++ r) = encPath q ++ itemPath r
  | [], _, _ => rfl
  | s :: q, h, r => by
      have hs : s ≠ .box := fun e => absurd (h s (by simp)) (by rw [e]; decide)
      rw [List.cons_append, itemPath_cons hs,
        itemPath_append_ppath (fun s' hs' => h s' (by simp [hs'])) r]
      rfl

/-- ⭐The image path of an item `u.box`, followed by `p`. -/
theorem itemPath_item {u : VarSymb} (hu : PPath u.path) (p : List Step) :
    itemPath ((VarSymb.step u .box).ext p).path = encPath u.path ++ itemTail ++ p := by
  rw [VarSymb.ext_path]
  change itemPath ((u.path ++ [Step.box]) ++ p) = _
  rw [List.append_assoc, itemPath_append_ppath hu, List.append_assoc]
  rfl

theorem encStep_proj {s : Step} (hs : s.isStruct = true) : (encStep s).isStruct = true := by
  unfold encStep
  split_ifs <;> cases s <;> first | rfl | exact absurd hs (by decide) | cases hs

/-- One projection step, read in the `bc` type. -/
theorem bc_encStep {T U : VarType} {s : Step} (hs : s.isStruct = true) (h : T.step s = some U) :
    T.bc.step (encStep s) = some U.bc := by
  cases s with
  | fst =>
      cases T with
      | VTypeProd A B => cases h; simp [encStep, VarType.bcB, VarType.step]
      | _ => cases h
  | snd =>
      cases T with
      | VTypeProd A B => cases h; simp [encStep, VarType.bcB, VarType.step]
      | _ => cases h
  | here =>
      cases T with
      | VTypeBox A =>
          obtain ⟨hT, rfl⟩ := VarType.step_here h
          simp [encStep, VarType.bc, VarType.bcB, VarType.step, hT]
      | _ => cases h
  | _ => cases hs

/-- ⭐A reachable address's projections, encoded and read from a variable of its root's `bc` type,
    reach the `bc` type of the address. -/
theorem ref_enc_bc {l : List VarType} {Δ : Ctx} {z : Root} {R : VarType} :
    ∀ {u : VarSymb} {T : VarType}, (ctxOf l).ref u = some T → (ctxOf l).ref (.root u.rt) = some R →
      Δ.ref (.root z) = some R.bc → Δ.ref ((VarSymb.root z).ext (encPath u.path)) = some T.bc
  | .root r, T, h, hR, hz => by
      change (ctxOf l).ref (.root r) = some R at hR
      rw [hR] at h
      cases h
      exact hz
  | .step u s, T, h, hR, hz => by
      have hproj : s.isStruct = true := (reach_ppath h).1 s (by simp [VarSymb.path])
      simp only [Ctx.ref, if_pos hproj] at h
      cases hU : (ctxOf l).ref u with
      | none => rw [hU] at h; cases h
      | some U =>
          rw [hU] at h
          have ih := ref_enc_bc hU hR hz
          change Δ.ref ((VarSymb.root z).ext (encPath (u.path ++ [s]))) = _
          rw [show encPath (u.path ++ [s]) = encPath u.path ++ [encStep s] from
            List.map_append, VarSymb.ext_step]
          simp only [Ctx.ref, if_pos (encStep_proj hproj), ih, Option.bind_some]
          exact bc_encStep hproj h

/-- ⭐The image of an item `u.box` read from a root `z` holding `u`'s root's box contents: `u`'s
    projections encoded, then `itemTail`.  Arrows take `z` to be the root's image (`itemImg`),
    abstraction the slot.  Without T this is `u` rerooted at `z` (`itemAt_noT`). -/
def itemAt (z : Root) (u : VarSymb) : VarSymb :=
  (VarSymb.root z).ext (encPath u.path ++ itemTail)

theorem itemAt_noT (hT : ModalSys.T = false) (z : Root) (u : VarSymb) :
    itemAt z u = u.reroot z := by
  rw [itemAt, encPath_noT hT, itemTail_noT hT, List.append_nil, VarSymb.reroot_eq]

theorem itemAt_rt (z : Root) (u : VarSymb) : (itemAt z u).rt = z := VarSymb.ext_rt _ _

theorem itemAt_path (z : Root) (u : VarSymb) : (itemAt z u).path = encPath u.path ++ itemTail := by
  rw [itemAt, VarSymb.ext_path]
  rfl

theorem PPath.encPath {p : List Step} (h : PPath p) : PPath (encPath p) := fun s hs => by
  obtain ⟨s', hs', rfl⟩ := List.mem_map.mp hs
  exact encStep_proj (h s' hs')

theorem PPath.itemTail : PPath itemTail := fun s hs => by
  unfold V12M.BArrow.itemTail at hs
  split_ifs at hs
  · rw [List.mem_singleton.mp hs]
    rfl
  · cases hs

/-- The image path of an item is a projection path. -/
theorem itemAt_ppath {u : VarSymb} (hu : PPath u.path) (z : Root) : PPath (itemAt z u).path := by
  rw [itemAt_path]
  exact (PPath.encPath hu).append PPath.itemTail

/-- ⭐An item `u.box`, for `u : □T`, lands at type `T`. -/
theorem ref_item {l : List VarType} {Δ : Ctx} {z : Root} {R : VarType} {u : VarSymb}
    {T : VarType} (hu : (ctxOf l).ref u = some (.VTypeBox T))
    (hR : (ctxOf l).ref (.root u.rt) = some R) (hz : Δ.ref (.root z) = some R.bc) :
    Δ.ref (itemAt z u) = some T := by
  have h := ref_enc_bc hu hR hz
  rw [itemAt, VarSymb.ext_append]
  unfold itemTail
  by_cases hT : ModalSys.T = true
  · rw [if_pos hT]
    change Δ.ref (.step ((VarSymb.root z).ext (encPath u.path)) .fst) = _
    simp only [Ctx.ref, Step.isStruct, if_true, h, Option.bind_some, VarType.bc, hT, VarType.bcB]
    rfl
  · rw [if_neg hT]
    simpa [VarType.bc, VarType.bcB, hT] using h

/-! ## The renaming of an arrow -/

/-- The image of a root under an index map on variables. -/
def imgRoot (img : ℕ → ℕ) : Root → Root
  | .free r => .free (img r)
  | .bnd n => .bnd n

/-- The image of an item `u.box`: from its root's image, `u`'s projections encoded, then
    `itemTail`.  Without T this is `u` rerooted (`itemAt_noT`). -/
abbrev itemImg (img : ℕ → ℕ) (u : VarSymb) : VarSymb := itemAt (imgRoot img u.rt) u

/-- ⭐The renaming of an arrow: the item `u.box` goes to its image (`itemImg`). -/
def arrowS (σ : Signature) (Δ : Ctx) (img : ℕ → ℕ) : Subst σ Δ where
  ty v := match v with
  | .step u .box => .ren (itemImg img u)
  | _ => .hide

/-- Where an arrow sends annotation indices: the root renamed, the path as `itemPath` sends it. -/
instance (σ : Signature) (Δ : Ctx) (img : ℕ → ℕ) : (arrowS σ Δ img).NoOptVal :=
  ⟨fun _ => Or.inr rfl⟩

def arrowIdx (img : ℕ → ℕ) (a : VarSymb) : VarSymb :=
  (VarSymb.root (imgRoot img a.rt)).ext (itemPath a.path)

/-- The images of the variables are declared at the `bc` types. -/
def ImgOk (l : List VarType) (Δ : Ctx) (img : ℕ → ℕ) : Prop :=
  ∀ r, r < l.length → Δ.ref (.root (.free (img r))) = some (rootTy l r).bc

/-! ## Node languages as lists of entries (docs §12.57, S4)

A node's language is an ordered list of **entries**: a root declared at a type, or a witness root
whose content has a type.  `ctxOfE` is the one map from such lists to contexts; a list of types is
the case of declarations only (`ctxOfE_map_decl`). -/

/-- A root of a node language: declared at a type, or a witness of a content type. -/
inductive Entry where
  | decl (A : VarType)
  | wit (X : VarType)
  deriving DecidableEq

/-- An entry's type: the declared type, or the witness's content type. -/
def Entry.ty : Entry → VarType
  | .decl A => A
  | .wit X => X

def Entry.isWit : Entry → Bool
  | .decl _ => false
  | .wit _ => true

/-- ⭐**The context of a list of entries**, newest first: the `n`-th is the root `free n`. -/
def ctxOfE : List Entry → Ctx
  | [] => Ctx.empty
  | .decl A :: l => (ctxOfE l).insert (.free l.length) A
  | .wit X :: l => (ctxOfE l).addWit l.length X

/-- A node's context is a root context: no home. -/
theorem ctxOfE_home : ∀ l : List Entry, (ctxOfE l).home = none
  | [] => rfl
  | .decl _ :: l => ctxOfE_home l
  | .wit _ :: l => ctxOfE_home l

/-- Which positions of a list hold witnesses. -/
def Entry.marks (l : List Entry) (n : ℕ) : Bool := (l.reverse[n]?.map Entry.isWit).getD false

theorem ctxOfE_nil : ctxOfE [] = Ctx.empty := rfl

theorem ctxOfE_cons_decl (A : VarType) (l : List Entry) :
    ctxOfE (.decl A :: l) = (ctxOfE l).insert (.free l.length) A := rfl

theorem ctxOfE_cons_wit (X : VarType) (l : List Entry) :
    ctxOfE (.wit X :: l) = (ctxOfE l).addWit l.length X := rfl

theorem ctxOfW_congr {W W' : ℕ → Bool} :
    ∀ {l : List VarType}, (∀ n < l.length, W n = W' n) → ctxOfW W l = ctxOfW W' l
  | [], _ => rfl
  | A :: l, h => by
      have hl : W l.length = W' l.length := h _ (by simp only [List.length_cons]; omega)
      have ih := ctxOfW_congr (l := l) fun n hn => h n (by simp only [List.length_cons]; omega)
      cases hw : W l.length
      · rw [ctxOfW_cons_var hw, ctxOfW_cons_var (hl ▸ hw), ih]
      · rw [ctxOfW_cons_wit hw, ctxOfW_cons_wit (hl ▸ hw), ih]

omit [ModalSys] in
theorem Entry.marks_cons_lt (e : Entry) (l : List Entry) {n : ℕ} (hn : n < l.length) :
    Entry.marks (e :: l) n = Entry.marks l n := by
  unfold Entry.marks
  rw [List.reverse_cons, List.getElem?_append_left (by simpa using hn)]

omit [ModalSys] in
theorem Entry.marks_cons_length (e : Entry) (l : List Entry) :
    Entry.marks (e :: l) l.length = e.isWit := by
  unfold Entry.marks
  rw [List.reverse_cons, List.getElem?_append_right (by simp)]
  simp

/-- ⭐**Entries are marks and types**: the bridge to `ctxOfW`, through which its lemmas transfer. -/
theorem ctxOfE_eq : ∀ l : List Entry, ctxOfE l = ctxOfW (Entry.marks l) (l.map Entry.ty)
  | [] => rfl
  | e :: l => by
      have hc : ctxOfW (Entry.marks (e :: l)) (l.map Entry.ty) =
          ctxOfW (Entry.marks l) (l.map Entry.ty) :=
        ctxOfW_congr fun n hn => Entry.marks_cons_lt e l (by simpa using hn)
      have hlen : (l.map Entry.ty).length = l.length := List.length_map _
      cases e with
      | decl A =>
          rw [List.map_cons, ctxOfW_cons_var (by rw [hlen, Entry.marks_cons_length]; rfl), hc,
            hlen, ← ctxOfE_eq l]
          rfl
      | wit X =>
          rw [List.map_cons, ctxOfW_cons_wit (by rw [hlen, Entry.marks_cons_length]; rfl), hc,
            hlen, ← ctxOfE_eq l]
          rfl

/-- A list of types is a list of declarations. -/
theorem ctxOfE_map_decl (l : List VarType) : ctxOfE (l.map .decl) = ctxOf l := by
  rw [ctxOfE_eq, List.map_map, show Entry.ty ∘ Entry.decl = id from rfl, List.map_id]
  refine ctxOfW_congr fun n _ => ?_
  unfold Entry.marks
  rw [← List.map_reverse, List.getElem?_map]
  cases l.reverse[n]? <;> rfl

theorem ctxOfE_decl {l : List Entry} {v : VarSymb} {T : VarType} (h : ctxOfE l v = some T) :
    ∃ r, v = .root (.free r) ∧ r < l.length := by
  rw [ctxOfE_eq] at h
  obtain ⟨r, hr, -, hlt⟩ := ctxOfW_decl h
  exact ⟨r, hr, by simpa using hlt⟩

theorem ctxOfE_root (l : List Entry) (r : ℕ) :
    ctxOfE l (.root (.free r)) = match l.reverse[r]? with
      | some (.decl A) => some A
      | _ => none := by
  rw [ctxOfE_eq, ctxOfW_root, ← List.map_reverse, List.getElem?_map]
  unfold Entry.marks
  cases l.reverse[r]? with
  | none => rfl
  | some e => cases e <;> rfl

theorem ctxOfE_wit_spec {l : List Entry} {y : VarSymb} {X : VarType}
    (h : (ctxOfE l).wit y = some X) : ModalSys.Opt = true ∧ ModalSys.keepOpt = false ∧
      ∃ r, y = .root (.free r) ∧ l.reverse[r]? = some (.wit X) := by
  rw [ctxOfE_eq] at h
  obtain ⟨hO, hk, r, rfl, hW, hr⟩ := ctxOfW_wit_spec h
  refine ⟨hO, hk, r, rfl, ?_⟩
  rw [← List.map_reverse, List.getElem?_map] at hr
  unfold Entry.marks at hW
  cases he : l.reverse[r]? with
  | none => rw [he] at hr; cases hr
  | some e =>
      rw [he] at hr hW
      cases e with
      | decl A => cases hW
      | wit X' => cases hr; rfl

theorem ctxOfE_fresh {l : List Entry} {n : ℕ} (h : l.length ≤ n) :
    (ctxOfE l).RootFresh (.free n) := by
  rw [ctxOfE_eq]
  exact ctxOfW_fresh (by simpa using h)

/-- ⭐A list of entries presents its context: each root declared, or made a witness, fresh. -/
instance presented_ctxOfE : ∀ l : List Entry, (ctxOfE l).Presented
  | [] => inferInstanceAs Ctx.empty.Presented
  | .decl A :: l => (presented_ctxOfE l).insertFree l.length (ctxOfE_fresh le_rfl) A
  | .wit X :: l => (presented_ctxOfE l).witAt l.length (ctxOfE_fresh le_rfl) X

theorem ctxOfE_le_append : ∀ (l' l : List Entry), (ctxOfE l).Le (ctxOfE (l' ++ l))
  | [], l => Ctx.Le.refl _
  | e :: l', l => by
      refine (ctxOfE_le_append l' l).trans ?_
      cases e with
      | decl A => exact Ctx.le_insert (ctxOfE_fresh le_rfl).rf A
      | wit X => exact Ctx.le_addWit (ctxOfE_fresh le_rfl) X

theorem ctxOfE_le_of_suffix {l l' : List Entry} (h : l <:+ l') : (ctxOfE l).Le (ctxOfE l') := by
  obtain ⟨e, rfl⟩ := h
  exact ctxOfE_le_append e l

instance ctxOfE_flat (l : List Entry) : (ctxOfE l).Flat := by
  rw [ctxOfE_eq]; exact ctxOfW_flat _

/-- ⭐**A suffix's context is the initial part of its length.** -/
theorem ctxOfE_upTo_suffix {cl l : List Entry} (h : cl <:+ l) :
    (ctxOfE l).upTo cl.length = ctxOfE cl := by
  have hm : (cl.map Entry.ty) <:+ (l.map Entry.ty) := h.map _
  rw [ctxOfE_eq, ctxOfE_eq, show cl.length = (cl.map Entry.ty).length by simp,
    ctxOfW_upTo_suffix hm]
  obtain ⟨e, rfl⟩ := h
  refine ctxOfW_congr fun n hn => ?_
  unfold Entry.marks
  rw [List.reverse_append, List.getElem?_append_left (by simpa using hn)]

/-- `ImgOk` over a context's declared roots. -/
def ImgOkC (Γ Δ : Ctx) (img : ℕ → ℕ) : Prop :=
  ∀ r A, Γ (.root (.free r)) = some A → Δ.ref (.root (.free (img r))) = some A.bc

theorem ImgOkC.mono {Γ Δ Δ' : Ctx} (h : Δ.Le Δ') {img : ℕ → ℕ} (himg : ImgOkC Γ Δ img) :
    ImgOkC Γ Δ' img := fun r A hr => h.ref (himg r A hr)

theorem imgOk_iff (l : List VarType) (Δ : Ctx) (img : ℕ → ℕ) :
    ImgOk l Δ img ↔ ImgOkC (ctxOf l) Δ img := by
  constructor
  · intro h r A hr
    have hlt : r < l.length := by
      by_contra hge
      rw [ctxOf_root, List.getElem?_eq_none (by rw [List.length_reverse]; omega)] at hr
      cases hr
    rw [ctxOf_root_lt hlt] at hr
    cases hr
    exact h r hlt
  · intro h r hr
    exact h r _ (ctxOf_root_lt hr)

theorem boxIn_item [ModalSys.FourOff] {l : List VarType} {v : VarSymb} {T : VarType}
    (h : (ctxOf l).boxIn v = some T) :
    ∃ u, v = .step u .box ∧ (ctxOf l).ref u = some (.VTypeBox T) := by
  match v with
  | .step u .box => exact ⟨u, rfl, (Ctx.boxIn_box h).2⟩
  | .step u .keep =>
      obtain ⟨hF, _⟩ := Ctx.boxIn_keep h
      rw [ModalSys.FourOff.noFour] at hF
      cases hF
  | .root _ => cases h
  | .step _ .fst => cases h
  | .step _ .snd => cases h
  | .step _ .dia => cases h
  | .step _ .here => cases h

/-- The root of a reachable address is declared at its own type. -/
theorem ref_rt {l : List VarType} {u : VarSymb} {T : VarType}
    (h : (ctxOf l).ref u = some T) :
    ∃ r, u.rt = .free r ∧ r < l.length ∧ (ctxOf l).ref (.root u.rt) = some (rootTy l r) := by
  obtain ⟨_, r, hr⟩ := reach_ppath h
  have hdecl : (ctxOf l).ref (.root u.rt) ≠ none := by
    intro hn
    have hfr : ∀ v : VarSymb, v.rt = u.rt → (ctxOf l).ref v = none :=
      Ctx.ref_none_of_rootFresh (fun v hv => by
        cases hc : ctxOf l v with
        | none => rfl
        | some U =>
            obtain ⟨r', rfl⟩ := ctxOf_decl hc
            change VarSymb.rt (.root (.free r')) = u.rt at hv
            rw [← hv] at hn
            change ctxOf l (.root (.free r')) = none at hn
            rw [hc] at hn
            cases hn)
    rw [hfr u rfl] at h
    cases h
  have hlt : r < l.length := by
    by_contra hge
    apply hdecl
    rw [hr]
    exact (ctxOf_fresh (Nat.le_of_not_lt hge)) _ rfl
  refine ⟨r, hr, hlt, ?_⟩
  rw [hr]
  exact ctxOf_root_lt hlt

theorem ok_arrowS [ModalSys.FourOff] {σ : Signature} {l : List VarType} {Δ : Ctx} {img : ℕ → ℕ}
    (himg : ImgOk l Δ img) : Subst.Ok (ctxOf l).boxIn (arrowS σ Δ img) := by
  refine ⟨fun v T _ hv => ?_, by wit_triv⟩
  obtain ⟨u, rfl, hu⟩ := boxIn_item hv
  obtain ⟨r, hr, hlt, hR⟩ := ref_rt hu
  change Δ.ref (itemImg img u) = some T
  have hz : Δ.ref (.root (imgRoot img u.rt)) = some (rootTy l r).bc := by
    rw [hr]
    exact himg r hlt
  exact ref_item hu hR hz

omit [ModalSys] in
/-- Two projection paths, each followed by a level step, agree only if the paths and the steps
    do. -/
theorem ppath_level : ∀ {p q : List Step} {s t : Step} {k m : List Step}, PPath p → PPath q →
    s.isStruct = false → t.isStruct = false → p ++ s :: k = q ++ t :: m →
      p = q ∧ s = t ∧ k = m
  | [], [], _, _, _, _, _, _, _, _, h => by
      simp only [List.nil_append, List.cons.injEq] at h
      exact ⟨rfl, h⟩
  | [], b :: q, _, _, _, _, _, hq, hs, _, h => by
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      exact absurd (h.1 ▸ hq b (by simp)) (by rw [hs]; decide)
  | a :: p, [], _, _, _, _, hp, _, _, ht, h => by
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      exact absurd (h.1 ▸ hp a (by simp)) (by rw [ht]; decide)
  | a :: p, b :: q, _, _, _, _, hp, hq, hs, ht, h => by
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨hab, h'⟩ := h
      obtain ⟨e₁, e₂, e₃⟩ := ppath_level (fun s' hs' => hp s' (by simp [hs']))
        (fun s' hs' => hq s' (by simp [hs'])) hs ht h'
      exact ⟨by rw [hab, e₁], e₂, e₃⟩

/-- The index map of an arrow at an item is the item's image. -/
theorem arrowIdx_item {img : ℕ → ℕ} {u : VarSymb} (hu : PPath u.path) :
    arrowIdx img (.step u .box) = itemAt (imgRoot img u.rt) u := by
  have h := itemPath_item hu []
  rw [List.append_nil] at h
  unfold arrowIdx
  change (VarSymb.root (imgRoot img u.rt)).ext (itemPath ((VarSymb.step u .box).ext []).path) = _
  rw [h]
  rfl

theorem coh_arrowS [ModalSys.FourOff] {σ : Signature} {l : List VarType} {Δ : Ctx} {img : ℕ → ℕ}
    (himg : ImgOk l Δ img) : Subst.Coh (arrowIdx img) (ctxOf l).boxIn (arrowS σ Δ img) := by
  refine Subst.coh_of (ok_arrowS himg) ?_
  intro v T _ hv p _
  obtain ⟨u, rfl, hu⟩ := boxIn_item hv
  change (itemImg img u).ext p = (VarSymb.root (imgRoot img _)).ext _
  rw [itemPath_item (reach_ppath hu).1 p, VarSymb.ext_rt,
    VarSymb.ext_append (VarSymb.root _) (encPath u.path ++ itemTail) p]
  rfl

/-! ## The renaming of a witness arrow -/

/-- ⭐The renaming of an arrow into the extent of `x`: items as for `□`, and `x.dia` to the
    variable `cx` holding `x`'s content. -/
def arrowXS (σ : Signature) (Δ : Ctx) (img : ℕ → ℕ) (x : VarSymb) (cx : ℕ) :
    Subst σ Δ where
  ty v := match v with
  | .step u .box => .ren (itemImg img u)
  | .step u .dia => if u = x then .ren (.root (.free cx)) else .hide
  | _ => .hide

open Classical in
instance (σ : Signature) (Δ : Ctx) (img : ℕ → ℕ) (x : VarSymb) (cx : ℕ) :
    (arrowXS σ Δ img x cx).NoOptVal :=
  ⟨fun _ => Or.inr rfl⟩

/-- Where a witness arrow sends annotation indices: below `x.dia` to below `cx`. -/
def arrowXIdx (img : ℕ → ℕ) (x : VarSymb) (cx : ℕ) (a : VarSymb) : VarSymb :=
  if a.rt = x.rt ∧ (x.path ++ [Step.dia]) <+: a.path then
    (VarSymb.root (.free cx)).ext (a.path.drop (x.path.length + 1))
  else arrowIdx img a

theorem diaIn_item [ModalSys.FourOff] {l : List VarType} {x v : VarSymb} {T : VarType}
    (h : ((ctxOf l).diaIn x) v = some T) :
    (∃ u, v = .step u .box ∧ (ctxOf l).ref u = some (.VTypeBox T)) ∨
      (v = .step x .dia ∧ (ctxOf l).ref x = some (.VTypeDia T)) := by
  match v with
  | .step u .dia =>
      obtain ⟨-, rfl, h⟩ := Ctx.diaIn_dia h
      refine Or.inr ⟨rfl, ?_⟩
      cases hx : (ctxOf l).ref u with
      | none => rw [hx] at h; cases h
      | some U =>
          rw [hx] at h
          cases U <;> cases h
          rfl
  | .step u .at =>
      have := (Ctx.diaIn_at h).1
      rw [show ModalSys.keepOpt = false by keepopt_off] at this
      cases this
  | .step u .box => exact Or.inl (boxIn_item (l := l) h)
  | .step u .keep => exact Or.inl (boxIn_item (l := l) h)
  | .root r => exact Or.inl (boxIn_item (l := l) h)
  | .step u .fst => exact Or.inl (boxIn_item (l := l) h)
  | .step u .snd => exact Or.inl (boxIn_item (l := l) h)
  | .step u .here => exact Or.inl (boxIn_item (l := l) h)

theorem ok_arrowXS [ModalSys.FourOff] {σ : Signature} {l : List VarType} {Δ : Ctx} {img : ℕ → ℕ}
    (himg : ImgOk l Δ img) {x : VarSymb} {X : VarType} (hx : (ctxOf l).ref x = some (.VTypeDia X))
    {cx : ℕ} (hcx : Δ.ref (.root (.free cx)) = some X) :
    Subst.Ok ((ctxOf l).diaIn x) (arrowXS σ Δ img x cx) := by
  refine ⟨fun v T _ hv => ?_, by wit_triv⟩
  rcases diaIn_item hv with ⟨u, rfl, hu⟩ | ⟨rfl, hxT⟩
  · exact ok_arrowS (σ := σ) himg (.step u .box) T rfl
      (by rw [Ctx.boxIn_box_of ModalSys.FourOff.keepOnly hu])
  · rw [hx] at hxT
    cases hxT
    change (if x = x then SubE.ren (.root (.free cx)) else .hide).OkRef X
    rw [if_pos rfl]
    exact hcx

theorem coh_arrowXS [ModalSys.FourOff] {σ : Signature} {l : List VarType} {Δ : Ctx}
    {img : ℕ → ℕ} (himg : ImgOk l Δ img) {x : VarSymb} {X : VarType}
    (hx : (ctxOf l).ref x = some (.VTypeDia X)) {cx : ℕ}
    (hcx : Δ.ref (.root (.free cx)) = some X) :
    Subst.Coh (arrowXIdx img x cx) ((ctxOf l).diaIn x) (arrowXS σ Δ img x cx) := by
  have hxp := (reach_ppath hx).1
  refine Subst.coh_of (ok_arrowXS himg hx hcx) ?_
  intro v T _ hv p _
  rcases diaIn_item hv with ⟨u, rfl, hu⟩ | ⟨rfl, _⟩
  · have hup := (reach_ppath hu).1
    have hnot : ¬ (((VarSymb.step u .box).ext p).rt = x.rt ∧
        (x.path ++ [Step.dia]) <+: ((VarSymb.step u .box).ext p).path) := by
      rintro ⟨_, k, hk⟩
      rw [VarSymb.ext_path] at hk
      change x.path ++ [Step.dia] ++ k = u.path ++ [Step.box] ++ p at hk
      simp only [List.append_assoc, List.singleton_append] at hk
      -- The first level step of `u.box.p` is the `box` after `u`; of `x.dia.k`, the `dia`.
      exact absurd (ppath_level hxp hup rfl rfl hk).2.1 (by simp)
    change (itemImg img u).ext p = arrowXIdx img x cx _
    rw [arrowXIdx, if_neg hnot, arrowIdx, itemPath_item hup p, VarSymb.ext_rt,
      VarSymb.ext_append (VarSymb.root _) (encPath u.path ++ itemTail) p]
    rfl
  · change (if x = x then SubE.ren (.root (.free cx)) else .hide).idxAlong p = _
    rw [if_pos rfl]
    have hpre : ((VarSymb.step x .dia).ext p).rt = x.rt ∧
        (x.path ++ [Step.dia]) <+: ((VarSymb.step x .dia).ext p).path :=
      ⟨VarSymb.ext_rt _ _, ⟨p, by rw [VarSymb.ext_path]; rfl⟩⟩
    change (VarSymb.root (.free cx)).ext p = arrowXIdx img x cx _
    rw [arrowXIdx, if_pos hpre, VarSymb.ext_path]
    change _ = (VarSymb.root (.free cx)).ext ((x.path ++ [Step.dia] ++ p).drop (x.path.length + 1))
    have hl : x.path.length + 1 = (x.path ++ [Step.dia]).length := by simp
    rw [hl, List.drop_left]

/-! ## Arrows from flat contexts (docs §12.57, S2) -/

/-- In a context of own variables a reachable address is a declared root followed by projections
    (under T possibly `here`). -/
theorem reach_ppathC {Γ : Ctx} (hf : Γ.Flat) :
    ∀ {v : VarSymb} {T : VarType}, Γ.ref v = some T →
      PPath v.path ∧ ∃ r, v.rt = .free r
  | .root r, T, h => by
      obtain ⟨r', hr'⟩ := hf.ty _ _ h
      cases hr'
      exact ⟨(fun _ hs => nomatch hs), _, rfl⟩
  | .step v s, T, h => by
      simp only [Ctx.ref] at h
      split_ifs at h with hs
      · cases hU : Γ.ref v with
        | none => rw [hU] at h; cases h
        | some U =>
            obtain ⟨hp, hr⟩ := reach_ppathC hf hU
            refine ⟨?_, hr⟩
            change PPath (v.path ++ [s])
            refine hp.append fun s' hs' => ?_
            rw [List.mem_singleton.mp hs']
            exact hs
      · obtain ⟨r, hr⟩ := hf.ty _ _ h
        cases hr

/-- ⭐A reachable address's projections, encoded and read from a variable of its root's `bc` type,
    reach the `bc` type of the address. -/
theorem ref_enc_bcC {Γ : Ctx} (hf : Γ.Flat) {Δ : Ctx} {z : Root} {R : VarType} :
    ∀ {u : VarSymb} {T : VarType}, Γ.ref u = some T → Γ.ref (.root u.rt) = some R →
      Δ.ref (.root z) = some R.bc → Δ.ref ((VarSymb.root z).ext (encPath u.path)) = some T.bc
  | .root r, T, h, hR, hz => by
      change Γ.ref (.root r) = some R at hR
      rw [hR] at h
      cases h
      exact hz
  | .step u s, T, h, hR, hz => by
      have hproj : s.isStruct = true := (reach_ppathC hf h).1 s (by simp [VarSymb.path])
      simp only [Ctx.ref, if_pos hproj] at h
      cases hU : Γ.ref u with
      | none => rw [hU] at h; cases h
      | some U =>
          rw [hU] at h
          have ih := ref_enc_bcC hf hU hR hz
          change Δ.ref ((VarSymb.root z).ext (encPath (u.path ++ [s]))) = _
          rw [show encPath (u.path ++ [s]) = encPath u.path ++ [encStep s] from
            List.map_append, VarSymb.ext_step]
          simp only [Ctx.ref, if_pos (encStep_proj hproj), ih, Option.bind_some]
          exact bc_encStep hproj h

/-- ⭐An item `u.box`, for `u : □T`, lands at type `T`. -/
theorem ref_itemC {Γ : Ctx} (hf : Γ.Flat) {Δ : Ctx} {z : Root} {R : VarType} {u : VarSymb}
    {T : VarType} (hu : Γ.ref u = some (.VTypeBox T))
    (hR : Γ.ref (.root u.rt) = some R) (hz : Δ.ref (.root z) = some R.bc) :
    Δ.ref (itemAt z u) = some T := by
  have h := ref_enc_bcC hf hu hR hz
  rw [itemAt, VarSymb.ext_append]
  unfold itemTail
  by_cases hT : ModalSys.T = true
  · rw [if_pos hT]
    change Δ.ref (.step ((VarSymb.root z).ext (encPath u.path)) .fst) = _
    simp only [Ctx.ref, Step.isStruct, if_true, h, Option.bind_some, VarType.bc, hT, VarType.bcB]
    rfl
  · rw [if_neg hT]
    simpa [VarType.bc, VarType.bcB, hT] using h

theorem boxIn_itemC [ModalSys.FourFalse] {Γ : Ctx} {v : VarSymb} {T : VarType}
    (h : Γ.boxIn v = some T) :
    ∃ u, v = .step u .box ∧ Γ.ref u = some (.VTypeBox T) := by
  match v with
  | .step u .box => exact ⟨u, rfl, (Ctx.boxIn_box h).2⟩
  | .step u .keep =>
      obtain ⟨hF, _⟩ := Ctx.boxIn_keep h
      rw [ModalSys.FourFalse.noFour] at hF
      cases hF
  | .root _ => cases h
  | .step _ .fst => cases h
  | .step _ .snd => cases h
  | .step _ .dia => cases h
  | .step _ .here => cases h

/-- The root of a reachable address is declared. -/
theorem ref_rtC {Γ : Ctx} (hf : Γ.Flat) {u : VarSymb} {T : VarType} (h : Γ.ref u = some T) :
    ∃ r R, u.rt = .free r ∧ Γ (.root u.rt) = some R := by
  obtain ⟨_, r, hr⟩ := reach_ppathC hf h
  cases hR : Γ (.root u.rt) with
  | some R => exact ⟨r, R, hr, rfl⟩
  | none =>
      exfalso
      have hfr : ∀ v : VarSymb, v.rt = u.rt → Γ.ref v = none :=
        Ctx.ref_none_of_rootFresh (fun v hv => by
          cases hc : Γ v with
          | none => rfl
          | some U =>
              obtain ⟨r', rfl⟩ := hf.ty _ _ hc
              change VarSymb.rt (.root (.free r')) = u.rt at hv
              rw [← hv] at hR
              change Γ (.root (.free r')) = none at hR
              rw [hc] at hR
              cases hR)
      rw [hfr u rfl] at h
      cases h

theorem ok_arrowSC [ModalSys.FourOff] {σ : Signature} {Γ : Ctx} (hf : Γ.Flat) {Δ : Ctx}
    {img : ℕ → ℕ} (himg : ImgOkC Γ Δ img) : Subst.Ok Γ.boxIn (arrowS σ Δ img) := by
  refine ⟨fun v T _ hv => ?_, by wit_triv⟩
  obtain ⟨u, rfl, hu⟩ := boxIn_itemC hv
  obtain ⟨r, R, hr, hR⟩ := ref_rtC hf hu
  change Δ.ref (itemImg img u) = some T
  have hz : Δ.ref (.root (imgRoot img u.rt)) = some R.bc := by
    rw [hr]
    exact himg r R (by rw [← hr]; exact hR)
  exact ref_itemC hf hu hR hz

theorem coh_arrowSC [ModalSys.FourOff] {σ : Signature} {Γ : Ctx} (hf : Γ.Flat) {Δ : Ctx}
    {img : ℕ → ℕ}
    (himg : ImgOkC Γ Δ img) : Subst.Coh (arrowIdx img) Γ.boxIn (arrowS σ Δ img) := by
  refine Subst.coh_of (ok_arrowSC hf himg) ?_
  intro v T _ hv p _
  obtain ⟨u, rfl, hu⟩ := boxIn_itemC hv
  change (itemImg img u).ext p = (VarSymb.root (imgRoot img _)).ext _
  rw [itemPath_item (reach_ppathC hf hu).1 p, VarSymb.ext_rt,
    VarSymb.ext_append (VarSymb.root _) (encPath u.path ++ itemTail) p]
  rfl

theorem diaIn_itemC [ModalSys.FourOff] {Γ : Ctx} {x v : VarSymb} {T : VarType}
    (h : (Γ.diaIn x) v = some T) :
    (∃ u, v = .step u .box ∧ Γ.ref u = some (.VTypeBox T)) ∨
      (v = .step x .dia ∧ Γ.ref x = some (.VTypeDia T)) := by
  match v with
  | .step u .dia =>
      obtain ⟨-, rfl, h⟩ := Ctx.diaIn_dia h
      refine Or.inr ⟨rfl, ?_⟩
      cases hx : Γ.ref u with
      | none => rw [hx] at h; cases h
      | some U =>
          rw [hx] at h
          cases U <;> cases h
          rfl
  | .step u .at =>
      have := (Ctx.diaIn_at h).1
      rw [show ModalSys.keepOpt = false by keepopt_off] at this
      cases this
  | .step u .box => exact Or.inl (boxIn_itemC h)
  | .step u .keep => exact Or.inl (boxIn_itemC h)
  | .root r => exact Or.inl (boxIn_itemC h)
  | .step u .fst => exact Or.inl (boxIn_itemC h)
  | .step u .snd => exact Or.inl (boxIn_itemC h)
  | .step u .here => exact Or.inl (boxIn_itemC h)

theorem ok_arrowXSC [ModalSys.FourOff] {σ : Signature} {Γ : Ctx} (hf : Γ.Flat) {Δ : Ctx}
    {img : ℕ → ℕ}
    (himg : ImgOkC Γ Δ img) {x : VarSymb} {X : VarType} (hx : Γ.ref x = some (.VTypeDia X))
    {cx : ℕ} (hcx : Δ.ref (.root (.free cx)) = some X) :
    Subst.Ok (Γ.diaIn x) (arrowXS σ Δ img x cx) := by
  refine ⟨fun v T _ hv => ?_, by wit_triv⟩
  rcases diaIn_itemC hv with ⟨u, rfl, hu⟩ | ⟨rfl, hxT⟩
  · exact ok_arrowSC (σ := σ) hf himg (.step u .box) T rfl
      (by rw [Ctx.boxIn_box_of ModalSys.FourOff.keepOnly hu])
  · rw [hx] at hxT
    cases hxT
    change (if x = x then SubE.ren (.root (.free cx)) else .hide).OkRef X
    rw [if_pos rfl]
    exact hcx

theorem coh_arrowXSC [ModalSys.FourOff] {σ : Signature} {Γ : Ctx} (hf : Γ.Flat) {Δ : Ctx}
    {img : ℕ → ℕ} (himg : ImgOkC Γ Δ img) {x : VarSymb} {X : VarType}
    (hx : Γ.ref x = some (.VTypeDia X)) {cx : ℕ}
    (hcx : Δ.ref (.root (.free cx)) = some X) :
    Subst.Coh (arrowXIdx img x cx) (Γ.diaIn x) (arrowXS σ Δ img x cx) := by
  have hxp := (reach_ppathC hf hx).1
  refine Subst.coh_of (ok_arrowXSC hf himg hx hcx) ?_
  intro v T _ hv p _
  rcases diaIn_itemC hv with ⟨u, rfl, hu⟩ | ⟨rfl, _⟩
  · have hup := (reach_ppathC hf hu).1
    have hnot : ¬ (((VarSymb.step u .box).ext p).rt = x.rt ∧
        (x.path ++ [Step.dia]) <+: ((VarSymb.step u .box).ext p).path) := by
      rintro ⟨_, k, hk⟩
      rw [VarSymb.ext_path] at hk
      change x.path ++ [Step.dia] ++ k = u.path ++ [Step.box] ++ p at hk
      simp only [List.append_assoc, List.singleton_append] at hk
      -- The first level step of `u.box.p` is the `box` after `u`; of `x.dia.k`, the `dia`.
      exact absurd (ppath_level hxp hup rfl rfl hk).2.1 (by simp)
    change (itemImg img u).ext p = arrowXIdx img x cx _
    rw [arrowXIdx, if_neg hnot, arrowIdx, itemPath_item hup p, VarSymb.ext_rt,
      VarSymb.ext_append (VarSymb.root _) (encPath u.path ++ itemTail) p]
    rfl
  · change (if x = x then SubE.ren (.root (.free cx)) else .hide).idxAlong p = _
    rw [if_pos rfl]
    have hpre : ((VarSymb.step x .dia).ext p).rt = x.rt ∧
        (x.path ++ [Step.dia]) <+: ((VarSymb.step x .dia).ext p).path :=
      ⟨VarSymb.ext_rt _ _, ⟨p, by rw [VarSymb.ext_path]; rfl⟩⟩
    change (VarSymb.root (.free cx)).ext p = arrowXIdx img x cx _
    rw [arrowXIdx, if_pos hpre, VarSymb.ext_path]
    change _ = (VarSymb.root (.free cx)).ext ((x.path ++ [Step.dia] ++ p).drop (x.path.length + 1))
    have hl : x.path.length + 1 = (x.path ++ [Step.dia]).length := by simp
    rw [hl, List.drop_left]

end BArrow

end V12M
