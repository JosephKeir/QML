import QML.QML_v12m_GItems

/-!
# QML v12m — the growing tree's node languages as lists of entries (4c-i, docs §12.57)

With arrow witnesses in force (`Opt` on, `keepOpt` off) an edge of the growing tree carries a
witness for each possible object of its parent: the child gets a **witness root** for each
possible address `y = r·p` of a parent root `r` (`p` a projection path to a `◇Y` component of
`r`'s type), of content type `Y`.  Node languages are therefore lists of entries (`Entry`,
`ctxOfE`), and this file builds the lists the tree makes.

* `VarType.diaPaths`: a type's possible components, ⭐`VarType.mem_diaPaths`.
* `Entry.gc` (a parent root at a child: `decl A ↦ decl A.gc`, `wit Y ↦ decl 𝟙`), `Entry.witsO`
  (the witness entries a root asks of an arrow out), `witsOf` (the witness block of a list).
* ⭐`childE`: a child's list at its birth — the parent's entries at their `gc` images (root `r`
  still the image of root `r`), then the witness block; ⭐`realE`: a realisation step — the
  committed root's `gc` image, then its witness entries.
* Positional lemmas: what each position declares (`childE_lt`, `childE_cx`, `childE_ge`,
  `realE_old`, `realE_new`, `realE_ge`) and which positions are witnesses (`childE_wit`,
  `realE_wit`); the witness maps `birthWit` and `realWit`, each sending a possible address to its
  witness root (⭐`birthWit_wit`, ⭐`realWit_wit`), injective and never an item's position.
* The gate: without arrow witnesses no witness entries are made (`witsOf_off`, `childE_off`,
  `realE_off`), so the lists of the existing trees stay lists of declarations
  (`map_decl_gc`).
-/

namespace V12M

/-- **Arrow witnesses are in force**: `Opt` on, `keepOpt` off (the regime of `Ctx.addWit`). -/
def ModalSys.arrowWit [ModalSys] : Bool := ModalSys.Opt && !ModalSys.keepOpt

theorem ModalSys.arrowWit_iff [ModalSys] :
    ModalSys.arrowWit = true ↔ ModalSys.Opt = true ∧ ModalSys.keepOpt = false := by
  simp [ModalSys.arrowWit]

theorem ModalSys.arrowWit_false [ModalSys] [ModalSys.NoArrowWit] : ModalSys.arrowWit = false := by
  cases h : ModalSys.arrowWit
  · rfl
  · obtain ⟨hO, hk⟩ := ModalSys.arrowWit_iff.mp h
    rw [ModalSys.NoArrowWit.noArrowWit hO] at hk
    cases hk

variable [ModalSys]

/-! ## Possible components -/

/-- A type's **possible components**: the projection paths to a `◇Y` component, with `Y`. -/
def VarType.diaPaths : VarType → List (List Step × VarType)
  | .VTypeProd A B => (A.diaPaths.map fun q => (.fst :: q.1, q.2)) ++
      (B.diaPaths.map fun q => (.snd :: q.1, q.2))
  | .VTypeBox A => if ModalSys.T then A.diaPaths.map fun q => (.here :: q.1, q.2) else []
  | .VTypeDia Y => [([], Y)]
  | _ => []

omit [ModalSys] in
theorem PPath.cons_iff {s : Step} {p : List Step} : PPath (s :: p) ↔ s.isStruct ∧ PPath p := by
  simp [PPath]

/-- ⭐The possible components are the projection paths to a `◇`. -/
theorem VarType.mem_diaPaths (A : VarType) :
    ∀ {p : List Step} {Y : VarType},
      (p, Y) ∈ A.diaPaths ↔ PPath p ∧ A.walk p = some (.VTypeDia Y) := by
  induction A with
  | Var => intro p Y; cases p <;> simp [diaPaths, VarType.walk, VarType.step]
  | VTypeOne => intro p Y; cases p <;> simp [diaPaths, VarType.walk, VarType.step]
  | VTypeProd A B ihA ihB =>
      intro p Y
      cases p with
      | nil => simp [diaPaths, VarType.walk]
      | cons s p =>
          rw [PPath.cons_iff]
          cases s <;> simp [diaPaths, VarType.walk, VarType.step, Step.isStruct, ihA, ihB]
  | VTypeBox A ih =>
      intro p Y
      cases p with
      | nil => simp [diaPaths, VarType.walk]
      | cons s p =>
          rw [PPath.cons_iff]
          cases hT : ModalSys.T <;> cases s <;>
            simp [diaPaths, VarType.walk, VarType.step, Step.isStruct, hT, ih]
  | VTypeDia Y' =>
      intro p Y
      cases p with
      | nil =>
          simp only [diaPaths, List.mem_cons, Prod.mk.injEq, true_and, List.not_mem_nil, or_false,
            PPath, IsEmpty.forall_iff, implies_true, walk, Option.some.injEq, VTypeDia.injEq]
          exact eq_comm
      | cons s p =>
          rw [PPath.cons_iff]
          cases s <;> simp [diaPaths, VarType.walk, VarType.step, Step.isStruct]

/-- A possible component's place among the type's. -/
def VarType.diaIdx (A : VarType) (p : List Step) : ℕ := (A.diaPaths.map Prod.fst).idxOf p

theorem VarType.diaIdx_lt {A : VarType} {p : List Step} {Y : VarType}
    (h : (p, Y) ∈ A.diaPaths) : A.diaIdx p < A.diaPaths.length := by
  have hm : p ∈ A.diaPaths.map Prod.fst := List.mem_map.mpr ⟨_, h, rfl⟩
  simpa [VarType.diaIdx] using List.idxOf_lt_length_of_mem hm

theorem VarType.diaPaths_idx {A : VarType} {p : List Step} {Y : VarType}
    (h : (p, Y) ∈ A.diaPaths) : A.diaPaths[A.diaIdx p]? = some (p, Y) := by
  have hm : p ∈ A.diaPaths.map Prod.fst := List.mem_map.mpr ⟨_, h, rfl⟩
  have hlt := VarType.diaIdx_lt h
  rw [List.getElem?_eq_getElem hlt]
  have hp : (A.diaPaths[A.diaIdx p]'hlt).1 = p := by
    have := List.getElem_idxOf (List.idxOf_lt_length_of_mem hm)
    simp only [List.getElem_map] at this
    exact this
  have hmem : A.diaPaths[A.diaIdx p]'hlt ∈ A.diaPaths := List.getElem_mem hlt
  generalize A.diaPaths[A.diaIdx p]'hlt = q at hmem hp ⊢
  obtain ⟨p', Y'⟩ := q
  simp only at hp
  subst hp
  have hY := ((A.mem_diaPaths).mp hmem).2
  rw [((A.mem_diaPaths).mp h).2] at hY
  cases hY
  rfl

theorem VarType.diaIdx_inj {A : VarType} {p p' : List Step} {Y : VarType}
    (h : (p, Y) ∈ A.diaPaths) (e : A.diaIdx p = A.diaIdx p') : p = p' := by
  have hm : p ∈ A.diaPaths.map Prod.fst := List.mem_map.mpr ⟨_, h, rfl⟩
  exact (List.idxOf_inj hm).mp e

/-- A flat context's addresses are its declared roots followed by projections. -/
theorem Ctx.Flat.addr {Γ : Ctx} (hf : Γ.Flat) :
    ∀ {u : VarSymb} {T : VarType}, Γ.ref u = some T →
      PPath u.path ∧ ∃ n R, u.rt = .free n ∧ Γ (.root (.free n)) = some R
  | .root r, T, h => by
      obtain ⟨n, hn⟩ := hf.ty _ T h
      cases hn
      exact ⟨fun _ hs => by simp [VarSymb.path] at hs, n, T, rfl, h⟩
  | .step v s, T, h => by
      by_cases hs : s.isStruct = true
      · change (if s.isStruct then (Γ.ref v).bind (·.step s) else
          Γ (.step v s)) = some T at h
        rw [if_pos hs] at h
        cases hU : Γ.ref v with
        | none => rw [hU] at h; cases h
        | some U =>
            obtain ⟨hp, n, R, hrt, hR⟩ := Ctx.Flat.addr hf hU
            refine ⟨fun t ht => ?_, n, R, hrt, hR⟩
            simp only [VarSymb.path, List.mem_append, List.mem_singleton] at ht
            rcases ht with ht | rfl
            · exact hp t ht
            · exact hs
      · change (if s.isStruct then (Γ.ref v).bind (·.step s) else
          Γ (.step v s)) = some T at h
        rw [if_neg hs] at h
        obtain ⟨r, hr⟩ := hf.ty _ _ h
        cases hr

namespace BArrow

/-! ## Entries at a child -/

/-- The type a parent's root has at a child: a declaration's `gc` type, and `𝟙` for a witness
    root (it has no box contents, as `gc` makes every leaf without `□`). -/
def Entry.gcTy : Entry → VarType
  | .decl A => A.gc
  | .wit _ => .VTypeOne

/-- A parent's root at a child: declared, at its `gc` type. -/
def Entry.gc (e : Entry) : Entry := .decl e.gcTy

/-- The witness entries a root asks of an arrow out, in path order: one for each possible
    component, with arrow witnesses in force; none for a witness root. -/
def Entry.witsO : Entry → List Entry
  | .decl A => if ModalSys.arrowWit then A.diaPaths.map fun q => .wit q.2 else []
  | .wit _ => []

/-- The same, newest first. -/
def Entry.wits (e : Entry) : List Entry := e.witsO.reverse

/-- ⭐**The witness block** of a list: its roots' witness entries, newest first. -/
def witsOf : List Entry → List Entry
  | [] => []
  | e :: l => e.wits ++ witsOf l

theorem witsOf_reverse : ∀ l : List Entry, (witsOf l).reverse = (l.reverse.map Entry.witsO).flatten
  | [] => rfl
  | e :: l => by
      rw [witsOf, List.reverse_append, witsOf_reverse l, Entry.wits, List.reverse_reverse,
        List.reverse_cons, List.map_append, List.flatten_append]
      simp

theorem Entry.witsO_wit {e : Entry} {i : ℕ} {f : Entry} (h : e.witsO[i]? = some f) :
    ModalSys.arrowWit = true ∧ ∃ Y, f = .wit Y := by
  cases e with
  | wit _ => simp [Entry.witsO] at h
  | decl A =>
      unfold Entry.witsO at h
      split_ifs at h with hw
      · rw [List.getElem?_map] at h
        cases hq : A.diaPaths[i]? with
        | none => rw [hq] at h; cases h
        | some q => rw [hq] at h; cases h; exact ⟨hw, _, rfl⟩
      · simp at h

/-- The witness entry of a possible component. -/
theorem Entry.witsO_idx {A : VarType} {p : List Step} {Y : VarType} (hw : ModalSys.arrowWit = true)
    (h : (p, Y) ∈ A.diaPaths) : (Entry.decl A).witsO[A.diaIdx p]? = some (.wit Y) := by
  rw [Entry.witsO, if_pos hw, List.getElem?_map, VarType.diaPaths_idx h]
  rfl

theorem Entry.witsO_length_decl {A : VarType} (hw : ModalSys.arrowWit = true) :
    (Entry.decl A).witsO.length = A.diaPaths.length := by
  simp [Entry.witsO, hw]

theorem witsOf_mem {l : List Entry} {f : Entry} (h : f ∈ witsOf l) :
    ModalSys.arrowWit = true ∧ ∃ Y, f = .wit Y := by
  induction l with
  | nil => cases h
  | cons e l ih =>
      rcases List.mem_append.mp h with h | h
      · obtain ⟨i, hi⟩ := List.getElem?_of_mem (List.mem_reverse.mp h)
        exact Entry.witsO_wit hi
      · exact ih h

/-! ## The gate -/

theorem Entry.witsO_off (h : ModalSys.arrowWit = false) (e : Entry) : e.witsO = [] := by
  cases e <;> simp [Entry.witsO, h]

theorem witsOf_off (h : ModalSys.arrowWit = false) : ∀ l : List Entry, witsOf l = []
  | [] => rfl
  | e :: l => by rw [witsOf, Entry.wits, Entry.witsO_off h, witsOf_off h l]; rfl

/-- A list of declarations at a child is the list of their `gc` types. -/
theorem map_decl_gc (l : List VarType) :
    (l.map Entry.decl).map Entry.gc = (l.map VarType.gc).map Entry.decl := by
  simp only [List.map_map]
  rfl

/-! ## Contexts of lists of entries: positions -/

/-- An older root of an extended list is as it was. -/
theorem ctxOfE_root_append_lt (b : List Entry) {l : List Entry} {r : ℕ} (h : r < l.length) :
    ctxOfE (b ++ l) (.root (.free r)) = ctxOfE l (.root (.free r)) := by
  rw [ctxOfE_root, ctxOfE_root, List.reverse_append,
    List.getElem?_append_left (by simpa using h)]

/-- ⭐**The witness roots of a list** are its witness entries, with arrow witnesses in force. -/
theorem ctxOfE_wit_root : ∀ (l : List Entry) (r : ℕ) (Y : VarType),
    (ctxOfE l).wit (.root (.free r)) = some Y ↔
      ModalSys.arrowWit = true ∧ l.reverse[r]? = some (.wit Y)
  | l, r, Y => by
      constructor
      · intro h
        obtain ⟨hO, hk, r', e, hr⟩ := ctxOfE_wit_spec h
        cases e
        exact ⟨ModalSys.arrowWit_iff.mpr ⟨hO, hk⟩, hr⟩
      · rintro ⟨hw, hr⟩
        induction l with
        | nil => cases hr
        | cons e l ih =>
            rw [List.reverse_cons] at hr
            by_cases hlt : r < l.length
            · rw [List.getElem?_append_left (by simpa using hlt)] at hr
              exact (ctxOfE_le_append [e] l).wit _ _ (ih hr)
            · by_cases he : r = l.length
              · subst he
                rw [List.getElem?_append_right (by simp)] at hr
                simp only [List.length_reverse, Nat.sub_self, List.getElem?_cons_zero,
                  Option.some.injEq] at hr
                subst hr
                obtain ⟨hO, hk⟩ := ModalSys.arrowWit_iff.mp hw
                exact Ctx.addWit_wit_of hO hk (ctxOfE_fresh le_rfl)
              · rw [List.getElem?_eq_none (by simp; omega)] at hr
                cases hr

theorem ctxOfE_wit_append_lt (b : List Entry) {l : List Entry} {r : ℕ} (h : r < l.length) :
    (ctxOfE (b ++ l)).wit (.root (.free r)) = (ctxOfE l).wit (.root (.free r)) := by
  have e : (b ++ l).reverse[r]? = l.reverse[r]? := by
    rw [List.reverse_append, List.getElem?_append_left (by simpa using h)]
  cases h₁ : (ctxOfE l).wit (.root (.free r)) with
  | none =>
      cases h₂ : (ctxOfE (b ++ l)).wit (.root (.free r)) with
      | none => rfl
      | some Y =>
          obtain ⟨hw, hr⟩ := (ctxOfE_wit_root _ r Y).mp h₂
          rw [e] at hr
          rw [(ctxOfE_wit_root l r Y).mpr ⟨hw, hr⟩] at h₁
          cases h₁
  | some Y =>
      obtain ⟨hw, hr⟩ := (ctxOfE_wit_root l r Y).mp h₁
      exact (ctxOfE_wit_root _ r Y).mpr ⟨hw, by rw [e]; exact hr⟩

/-- ⭐**A possible address of a list** is a declared root followed by a possible component of
    its type. -/
theorem ctxOfE_ref_dia {l : List Entry} {y : VarSymb} {Y : VarType}
    (h : (ctxOfE l).ref y = some (.VTypeDia Y)) :
    ∃ r A, y.rt = .free r ∧ l.reverse[r]? = some (.decl A) ∧ (y.path, Y) ∈ A.diaPaths := by
  obtain ⟨hp, r, A, hrt, hA⟩ := (ctxOfE_flat l).addr h
  have hA' := hA
  rw [ctxOfE_root] at hA'
  have hr : l.reverse[r]? = some (.decl A) := by
    revert hA'
    cases l.reverse[r]? with
    | none => intro h; cases h
    | some e => cases e <;> intro h <;> cases h; rfl
  refine ⟨r, A, hrt, hr, (A.mem_diaPaths).mpr ⟨hp, ?_⟩⟩
  have e := Ctx.ref_ext_ppath (ctxOfE l) y.path (.root y.rt) hp
  rw [← VarSymb.eq_root_ext y, h, hrt, Ctx.ref_nonproj _ rfl, hA] at e
  exact e.symm

/-- The newest root of a list's declaration. -/
theorem ctxOfE_ref_new (A : VarType) (l : List Entry) :
    (ctxOfE (.decl A :: l)).ref (.root (.free l.length)) = some A :=
  Ctx.ref_insert_root _ _ A

/-- An older root's addresses are reached as before. -/
theorem ctxOfE_ref_old {A : VarType} {l : List Entry} {u : VarSymb}
    (h : u.rt ≠ .free l.length) : (ctxOfE (.decl A :: l)).ref u = (ctxOfE l).ref u :=
  Ctx.ref_insert_ne A h

/-- Without arrow witnesses a list's context has no witness. -/
theorem ctxOfE_noWit [ModalSys.NoArrowWit] (l : List Entry) (y : VarSymb) :
    (ctxOfE l).wit y = none := by
  cases h : (ctxOfE l).wit y with
  | none => rfl
  | some X =>
      obtain ⟨hO, hk, -⟩ := ctxOfE_wit_spec h
      rw [ModalSys.NoArrowWit.noArrowWit hO] at hk
      cases hk

macro_rules
  | `(tactic| nowit_at $h:ident) =>
      `(tactic| (rw [V12M.BArrow.ctxOfE_noWit] at $h:ident; cases $h:ident; done))

macro_rules
  | `(tactic| opened_triv) => `(tactic| (intro _ _ h _; rw [V12M.BArrow.ctxOfE_noWit] at h; cases
      h))

/-- The root of a reachable address is declared, at its root type. -/
theorem ref_rtE {l : List Entry} {u : VarSymb} {T : VarType} (h : (ctxOfE l).ref u = some T) :
    ∃ r, u.rt = .free r ∧ r < l.length ∧
      (ctxOfE l).ref (.root u.rt) = some ((ctxOfE l).rootTy r) := by
  obtain ⟨r, R, hr, hR⟩ := ref_rtC inferInstance h
  rw [hr] at hR
  obtain ⟨r', e, hlt⟩ := ctxOfE_decl hR
  cases e
  refine ⟨r, hr, hlt, ?_⟩
  rw [hr, Ctx.ref_nonproj _ rfl, hR, Ctx.rootTy_of hR]

theorem rootTyE_new (A : VarType) (l : List Entry) :
    (ctxOfE (.decl A :: l)).rootTy l.length = A :=
  Ctx.rootTy_insert _ _ _

/-- A declared root's type. -/
theorem ctxOfE_root_of {l : List Entry} {r : ℕ} {A : VarType} (h : l.reverse[r]? = some (.decl A)) :
    ctxOfE l (.root (.free r)) = some A := by
  rw [ctxOfE_root, h]

end BArrow

/-! ## A child at its birth -/

namespace GArrow

open BArrow

/-- ⭐**A child's list at its birth**: the parent's entries at their `gc` images (root `r` the image
    of root `r`), then, newer, the witness block (a `□`-child), or the content's declaration (a
    `◇_x`-child). -/
def childE (l : List Entry) : Option VarSymb → VarType → List Entry
  | none, _ => witsOf l ++ l.map Entry.gc
  | some _, X => .decl X :: l.map Entry.gc

theorem childE_reverse_lt {l : List Entry} (k : Option VarSymb) (X : VarType) {r : ℕ}
    (h : r < l.length) : (childE l k X).reverse[r]? = (l.reverse[r]?).map Entry.gc := by
  cases k <;>
  · simp only [childE, List.reverse_append, List.reverse_cons]
    rw [← List.map_reverse, List.getElem?_append_left (by simpa using h), List.getElem?_map]

/-- A parent's root is declared at the child at its `gc` type. -/
theorem childE_lt (l : List Entry) (k : Option VarSymb) (X : VarType) {r : ℕ} {e : Entry}
    (h : l.reverse[r]? = some e) :
    ctxOfE (childE l k X) (.root (.free r)) = some e.gcTy := by
  have hlt : r < l.length := by
    have := (List.getElem?_eq_some_iff.mp h).1
    simpa using this
  rw [ctxOfE_root, childE_reverse_lt k X hlt, h]
  rfl

theorem childE_wit_lt (l : List Entry) (k : Option VarSymb) (X : VarType) {r : ℕ}
    (h : r < l.length) : (ctxOfE (childE l k X)).wit (.root (.free r)) = none := by
  cases hc : (ctxOfE (childE l k X)).wit (.root (.free r)) with
  | none => rfl
  | some Y =>
      obtain ⟨-, hr⟩ := (ctxOfE_wit_root _ r Y).mp hc
      rw [childE_reverse_lt k X h] at hr
      cases he : l.reverse[r]? with
      | none => rw [he] at hr; cases hr
      | some e => rw [he] at hr; cases hr

/-- A `◇_x`-child declares the content at the parent's length. -/
theorem childE_cx (l : List Entry) (x : VarSymb) (X : VarType) :
    ctxOfE (childE l (some x) X) (.root (.free l.length)) = some X := by
  have h : (childE l (some x) X).reverse[l.length]? = some (.decl X) := by
    simp [childE]
  rw [ctxOfE_root, h]

theorem childE_reverse_none (l : List Entry) (X : VarType) :
    (childE l none X).reverse = (l.map Entry.gc).reverse ++ (witsOf l).reverse :=
  List.reverse_append

/-- A `□`-child declares nothing beyond the parent's roots: the rest is the witness block. -/
theorem childE_ge {l : List Entry} {k : Option VarSymb} {X : VarType} {r : ℕ}
    (h : l.length ≤ r) (hk : k = none ∨ l.length < r) :
    ctxOfE (childE l k X) (.root (.free r)) = none := by
  rw [ctxOfE_root]
  cases k with
  | none =>
      rw [childE_reverse_none, List.getElem?_append_right (by simpa using h)]
      cases hf : (witsOf l).reverse[r - (l.map Entry.gc).reverse.length]? with
      | none => rfl
      | some f =>
          obtain ⟨-, Y, rfl⟩ := witsOf_mem (List.mem_reverse.mp (List.mem_of_getElem? hf))
          rfl
  | some x =>
      rcases hk with hk | hk
      · cases hk
      · rw [List.getElem?_eq_none (by simp [childE]; omega)]

/-- ⭐**The witness roots of a `□`-child** are the witness block's entries. -/
theorem childE_wit (l : List Entry) (X : VarType) (i : ℕ) (Y : VarType) :
    (ctxOfE (childE l none X)).wit (.root (.free (l.length + i))) = some Y ↔
      ModalSys.arrowWit = true ∧ (witsOf l).reverse[i]? = some (.wit Y) := by
  rw [ctxOfE_wit_root, childE_reverse_none,
    List.getElem?_append_right (show (l.map Entry.gc).reverse.length ≤ l.length + i by simp)]
  simp

/-- Without arrow witnesses a child is the parent's entries at their `gc` images. -/
theorem childE_off (h : ModalSys.arrowWit = false) (l : List Entry) (X : VarType) :
    childE l none X = l.map Entry.gc := by
  rw [childE, witsOf_off h, List.nil_append]

/-! ## The witness block's positions -/

/-- Where root `r`'s witness entries start in the block (oldest first). -/
def blockOff (l : List Entry) (r : ℕ) : ℕ := ((l.reverse.take r).map fun e => e.witsO.length).sum

theorem blockOff_succ {l : List Entry} {r : ℕ} {e : Entry} (h : l.reverse[r]? = some e) :
    blockOff l (r + 1) = blockOff l r + e.witsO.length := by
  unfold blockOff
  rw [List.take_add_one, h, List.map_append, List.sum_append]
  simp

theorem blockOff_mono (l : List Entry) {r r' : ℕ} (h : r ≤ r') : blockOff l r ≤ blockOff l r' := by
  unfold blockOff
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [List.take_add, List.map_append, List.sum_append]
  omega

/-- ⭐Root `r`'s witness entries sit in the block from `blockOff l r`, in path order. -/
theorem witsOf_idx {l : List Entry} {r : ℕ} {e : Entry} (h : l.reverse[r]? = some e)
    {i : ℕ} (hi : i < e.witsO.length) :
    (witsOf l).reverse[blockOff l r + i]? = e.witsO[i]? := by
  have hlt : r < l.reverse.length := (List.getElem?_eq_some_iff.mp h).1
  have hd : l.reverse.drop r = e :: l.reverse.drop (r + 1) := by
    rw [List.drop_eq_getElem_cons hlt]
    congr
    exact Option.some.inj ((List.getElem?_eq_getElem hlt).symm.trans h)
  rw [witsOf_reverse, ← List.take_append_drop r l.reverse, hd, List.map_append,
    List.flatten_append, List.map_cons, List.flatten_cons]
  have hlen : ((l.reverse.take r).map Entry.witsO).flatten.length = blockOff l r := by
    rw [List.length_flatten, List.map_map]
    rfl
  rw [List.getElem?_append_right (by omega), hlen, Nat.add_sub_cancel_left,
    List.getElem?_append_left hi]

/-- ⭐**The birth witness map**: a possible address of the parent to its witness root at a
    `□`-child — the block's entry for its root and path. -/
def birthWit (l : List Entry) (y : VarSymb) : ℕ :=
  match y.rt with
  | .free r => l.length + blockOff l r + (l.reverse.getD r (.decl .VTypeOne)).ty.diaIdx y.path
  | .bnd _ => 0

theorem birthWit_eq {l : List Entry} {y : VarSymb} {r : ℕ} {A : VarType} (hrt : y.rt = .free r)
    (hr : l.reverse[r]? = some (.decl A)) :
    birthWit l y = l.length + (blockOff l r + A.diaIdx y.path) := by
  unfold birthWit
  rw [hrt]
  dsimp only
  rw [List.getD_eq_getElem?_getD, hr]
  simp only [Option.getD_some, Entry.ty]
  omega

/-- ⭐The witness root a `□`-child has for a possible address of its parent. -/
theorem birthWit_wit (hw : ModalSys.arrowWit = true) {l : List Entry} {y : VarSymb} {Y : VarType}
    (hy : (ctxOfE l).ref y = some (.VTypeDia Y)) (X : VarType) :
    (ctxOfE (childE l none X)).wit (.root (.free (birthWit l y))) = some Y := by
  obtain ⟨r, A, hrt, hr, hp⟩ := ctxOfE_ref_dia hy
  rw [birthWit_eq hrt hr, childE_wit]
  refine ⟨hw, ?_⟩
  have hi : A.diaIdx y.path < (Entry.decl A).witsO.length := by
    rw [Entry.witsO_length_decl hw]
    exact VarType.diaIdx_lt hp
  rw [witsOf_idx hr hi, Entry.witsO_idx hw hp]

/-- The witness roots are newer than every root of the parent: never an item's image. -/
theorem birthWit_ge {l : List Entry} {y : VarSymb} {Y : VarType}
    (hy : (ctxOfE l).ref y = some (.VTypeDia Y)) : l.length ≤ birthWit l y := by
  obtain ⟨r, A, hrt, hr, -⟩ := ctxOfE_ref_dia hy
  rw [birthWit_eq hrt hr]
  omega

theorem lt_blockOff {l : List Entry} {r r' : ℕ} {e : Entry} (h : l.reverse[r]? = some e)
    (hrr : r < r') {i : ℕ} (hi : i < e.witsO.length) : blockOff l r + i < blockOff l r' := by
  have := blockOff_mono l (Nat.succ_le_of_lt hrr)
  rw [blockOff_succ h] at this
  omega

/-- ⭐**Distinct possible addresses have distinct witness roots.** -/
theorem birthWit_inj (hw : ModalSys.arrowWit = true) {l : List Entry} {y y' : VarSymb}
    {Y Y' : VarType} (hy : (ctxOfE l).ref y = some (.VTypeDia Y))
    (hy' : (ctxOfE l).ref y' = some (.VTypeDia Y')) (e : birthWit l y = birthWit l y') :
    y = y' := by
  obtain ⟨r, A, hrt, hr, hp⟩ := ctxOfE_ref_dia hy
  obtain ⟨r', A', hrt', hr', hp'⟩ := ctxOfE_ref_dia hy'
  rw [birthWit_eq hrt hr, birthWit_eq hrt' hr'] at e
  have hi : A.diaIdx y.path < (Entry.decl A).witsO.length := by
    rw [Entry.witsO_length_decl hw]; exact VarType.diaIdx_lt hp
  have hi' : A'.diaIdx y'.path < (Entry.decl A').witsO.length := by
    rw [Entry.witsO_length_decl hw]; exact VarType.diaIdx_lt hp'
  have hrr : r = r' := by
    rcases Nat.lt_trichotomy r r' with h | h | h
    · have := lt_blockOff hr h hi
      omega
    · exact h
    · have := lt_blockOff hr' h hi'
      omega
  subst hrr
  rw [hr] at hr'
  cases hr'
  have hpp : y.path = y'.path := VarType.diaIdx_inj hp (by omega)
  rw [VarSymb.eq_root_ext y, VarSymb.eq_root_ext y', hrt, hrt', hpp]

/-! ## A realisation step -/

/-- ⭐**A realisation step**: the child grows by the committed root's `gc` image, then, newer, its
    witness entries. -/
def realE (e : Entry) (tl : List Entry) : List Entry := e.wits ++ e.gc :: tl

theorem realE_reverse (e : Entry) (tl : List Entry) :
    (realE e tl).reverse = tl.reverse ++ (e.gc :: e.witsO) := by
  simp [realE, Entry.wits]

theorem realE_length (e : Entry) (tl : List Entry) :
    (realE e tl).length = tl.length + 1 + e.witsO.length := by
  simp [realE, Entry.wits]
  omega

theorem suffix_realE (e : Entry) (tl : List Entry) : tl <:+ realE e tl :=
  ⟨e.wits ++ [e.gc], by simp [realE]⟩

theorem realE_old (e : Entry) {tl : List Entry} {r : ℕ} (h : r < tl.length) :
    ctxOfE (realE e tl) (.root (.free r)) = ctxOfE tl (.root (.free r)) := by
  rw [realE, show e.wits ++ e.gc :: tl = (e.wits ++ [e.gc]) ++ tl by simp]
  exact ctxOfE_root_append_lt _ h

theorem realE_wit_old (e : Entry) {tl : List Entry} {r : ℕ} (h : r < tl.length) :
    (ctxOfE (realE e tl)).wit (.root (.free r)) = (ctxOfE tl).wit (.root (.free r)) := by
  rw [realE, show e.wits ++ e.gc :: tl = (e.wits ++ [e.gc]) ++ tl by simp]
  exact ctxOfE_wit_append_lt _ h

/-- The committed root is declared at its `gc` type. -/
theorem realE_new (e : Entry) (tl : List Entry) :
    ctxOfE (realE e tl) (.root (.free tl.length)) = some e.gcTy := by
  rw [ctxOfE_root, realE_reverse, List.getElem?_append_right (by simp)]
  simp [Entry.gc]

/-- Beyond the committed root's image a realisation step declares nothing. -/
theorem realE_ge (e : Entry) {tl : List Entry} {r : ℕ} (h : tl.length < r) :
    ctxOfE (realE e tl) (.root (.free r)) = none := by
  rw [ctxOfE_root, realE_reverse, List.getElem?_append_right (by simp; omega)]
  have hr : r - tl.reverse.length = (r - tl.length - 1) + 1 := by simp; omega
  rw [hr, List.getElem?_cons_succ]
  cases hf : e.witsO[r - tl.length - 1]? with
  | none => rfl
  | some f =>
      obtain ⟨-, Y, rfl⟩ := Entry.witsO_wit hf
      rfl

/-- ⭐**The witness roots of a block of witness entries** on top of any entry `b`: the entry's
    witness entries (`realE`'s, and a lift's over the residual). -/
theorem wits_cons_wit (e b : Entry) (tl : List Entry) (i : ℕ) (Y : VarType) :
    (ctxOfE (e.wits ++ b :: tl)).wit (.root (.free (tl.length + 1 + i))) = some Y ↔
      ModalSys.arrowWit = true ∧ e.witsO[i]? = some (.wit Y) := by
  have hrev : (e.wits ++ b :: tl).reverse = tl.reverse ++ (b :: e.witsO) := by
    simp [Entry.wits]
  rw [ctxOfE_wit_root, hrev, List.getElem?_append_right (by simp; omega)]
  have hr : tl.length + 1 + i - tl.reverse.length = i + 1 := by simp; omega
  rw [hr, List.getElem?_cons_succ]

/-- ⭐**The witness roots a realisation step adds** are the committed root's witness entries. -/
theorem realE_wit (e : Entry) (tl : List Entry) (i : ℕ) (Y : VarType) :
    (ctxOfE (realE e tl)).wit (.root (.free (tl.length + 1 + i))) = some Y ↔
      ModalSys.arrowWit = true ∧ e.witsO[i]? = some (.wit Y) :=
  wits_cons_wit e e.gc tl i Y

/-- Without arrow witnesses a realisation step adds the committed root's image only. -/
theorem realE_off (h : ModalSys.arrowWit = false) (e : Entry) (tl : List Entry) :
    realE e tl = e.gc :: tl := by
  rw [realE, Entry.wits, Entry.witsO_off h]
  rfl

/-- **The realisation witness map**: a possible component `p` of the committed root to its
    witness root. -/
def realWit (e : Entry) (tl : List Entry) (p : List Step) : ℕ := tl.length + 1 + e.ty.diaIdx p

/-- ⭐The witness root a realisation step adds for a possible component of the committed root. -/
theorem realWit_wit (hw : ModalSys.arrowWit = true) {A : VarType} (tl : List Entry)
    {p : List Step} {Y : VarType} (hp : (p, Y) ∈ A.diaPaths) :
    (ctxOfE (realE (.decl A) tl)).wit (.root (.free (realWit (.decl A) tl p))) = some Y :=
  (realE_wit _ tl _ Y).mpr ⟨hw, Entry.witsO_idx hw hp⟩

/-- The same over any entry `b` under the block. -/
theorem realWit_witB (hw : ModalSys.arrowWit = true) {A : VarType} (b : Entry) (tl : List Entry)
    {p : List Step} {Y : VarType} (hp : (p, Y) ∈ A.diaPaths) :
    (ctxOfE ((Entry.decl A).wits ++ b :: tl)).wit (.root (.free (realWit (.decl A) tl p))) =
      some Y :=
  (wits_cons_wit _ b tl _ Y).mpr ⟨hw, Entry.witsO_idx hw hp⟩

theorem realWit_gt (e : Entry) (tl : List Entry) (p : List Step) : tl.length < realWit e tl p := by
  unfold realWit
  omega

theorem realWit_inj {A : VarType} (tl : List Entry) {p p' : List Step} {Y : VarType}
    (hp : (p, Y) ∈ A.diaPaths) (e : realWit (.decl A) tl p = realWit (.decl A) tl p') : p = p' :=
  VarType.diaIdx_inj hp (by unfold realWit at e; simpa [Entry.ty] using e)

end GArrow

end V12M
