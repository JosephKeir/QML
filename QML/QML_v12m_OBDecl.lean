import QML.QML_v12m_OBRealise

/-!
# QML v12m — an OB edge's source: the committed declarations (docs §12.84 4)

An edge commits its source's entries oldest first.  Under `⇑` the source of its transfer cannot be
the committed part's own context `ctxOfE cl`: committing a witness entry would have to move a
formula of `(Γ.addWit n X).boxIn` down to `Γ.boxIn`, and under `⇑` a view records its home, whose
extra witness root breaks `Ctx.Le` (G's `Ctx.Le.kView_addWit` needs `⇑` off).  No view sees a
context's own witness roots, so the transfer's source is the committed **declarations** only,
`ctxOfD cl`: the same roots at the same positions, witness entries skipped.  Committing a witness
entry then changes nothing (`ctxOfD_cons_wit` is `rfl`).

* `ctxOfD`, `ctxOfD_fresh`, instances `Flat`/`Presented`.
* ⭐`ctxOfD_le_ctxOfE`, `ctxOfD_le_of_suffix`.
-/

namespace V12M

set_option linter.unusedSectionVars false

variable [ModalSys]

namespace OBArrow

open BArrow

/-- ⭐**The committed declarations of an entry list**: its declared roots at their positions, its
    witness entries skipped. -/
def ctxOfD : List Entry → Ctx
  | [] => Ctx.empty
  | .decl A :: l => (ctxOfD l).insert (.free l.length) A
  | .wit _ :: l => ctxOfD l

theorem ctxOfD_cons_decl (A : VarType) (l : List Entry) :
    ctxOfD (.decl A :: l) = (ctxOfD l).insert (.free l.length) A := rfl

theorem ctxOfD_cons_wit (X : VarType) (l : List Entry) : ctxOfD (.wit X :: l) = ctxOfD l := rfl

theorem ctxOfD_fresh : ∀ {l : List Entry} {n : ℕ}, l.length ≤ n → (ctxOfD l).RootFresh (.free n)
  | [], _, _ => Ctx.RootFresh.empty _
  | .decl A :: l, n, h =>
      (ctxOfD_fresh (l := l) (n := n) (by simp at h; omega)).insert_ne
        (fun e => by
          have := Root.free.inj e
          simp at h
          omega) A
  | .wit _ :: l, n, h => ctxOfD_fresh (l := l) (n := n) (by simp at h; omega)

instance ctxOfD_flat : ∀ l : List Entry, (ctxOfD l).Flat
  | [] => ⟨(fun _ _ h => nomatch h), (fun _ _ h => nomatch h), (fun _ _ h => nomatch h), rfl⟩
  | .decl A :: l =>
      haveI := ctxOfD_flat l
      inferInstanceAs ((ctxOfD l).insert (.free l.length) A).Flat
  | .wit _ :: l => ctxOfD_flat l

/-- ⭐The committed declarations present their context: each root declared, fresh. -/
instance presented_ctxOfD : ∀ l : List Entry, (ctxOfD l).Presented
  | [] => inferInstanceAs Ctx.empty.Presented
  | .decl A :: l => (presented_ctxOfD l).insertFree l.length (ctxOfD_fresh le_rfl) A
  | .wit _ :: l => presented_ctxOfD l

/-- ⭐The committed declarations are part of the list's context. -/
theorem ctxOfD_le_ctxOfE : ∀ l : List Entry, (ctxOfD l).Le (ctxOfE l)
  | [] => Ctx.Le.refl _
  | .decl A :: l => (ctxOfD_le_ctxOfE l).insert _ A
  | .wit X :: l => (ctxOfD_le_ctxOfE l).trans (Ctx.le_addWit (ctxOfE_fresh le_rfl) X)

theorem ctxOfD_le_of_suffix {cl l : List Entry} (h : cl <:+ l) : (ctxOfD cl).Le (ctxOfE l) :=
  (ctxOfD_le_ctxOfE cl).trans (ctxOfE_le_of_suffix h)

end OBArrow

end V12M
