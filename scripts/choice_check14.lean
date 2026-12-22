import QML.QML_v14_EqH
import QML.QML_v14_SubstLaws
import QML.QML_v14_LeibRel
import QML.QML_v14_LeibCong
import QML.QML_v14_Leibniz
import QML.QML_v14_EqHLaws
import QML.QML_v14_SeqND
import QML.QML_v14_MoveSubst
import QML.QML_v14_SeqMap
import QML.QML_v14_Size
import QML.QML_v14_SeqId
import QML.QML_v14_SubstComp
import QML.QML_v14_SeqSubst
import QML.QML_v14_SeqRepl
import QML.QML_v14_NDSeq
import QML.QML_v14_SeqReread
import QML.QML_v14_Barcan
import QML.QML_v14_SeqCut
import QML.QML_v14_NormalSeq

/-!
The V14 proof library is computable and free of `Classical.choice`, as `scripts/choice_check.lean`
checks for v12m and `scripts/choice_check13.lean` for V13.  The library is the import closure of
the modules above: syntax, moves and substitution, natural deduction, `≡` and Leibniz, and the
tree sequents with cut elimination, an algorithm (`Der.cutElimD`, plan §8 item 9), and normal
proofs with normalisation, an algorithm too (`QML_v14_Normal`, `QML_v14_NormalSeq`: `Proof.normalD`,
plan §7.2q).  Craig's algorithms (`Proof.craigD`) are choice-free too, but its `Prop` forms choose
the chains from the focus with `Classical.choice`, so `QML_v14_Craig*` stay outside.

Run by `scripts/qbuild.py --strict` (as `lake env lean scripts/choice_check14.lean`).  Over every
declaration of the `V14` namespace in that closure it reports a declaration that uses, directly, a
constant outside `V14` that depends on `Classical.choice`, and a `noncomputable` definition.  It
prints `CHOICE-OK` when there is neither, and `CHOICE-FAIL` otherwise.
-/

open Lean

/-- Does `n` depend on `Classical.choice`?  Memoised; cycles count as no. -/
partial def dependsOnChoice (env : Environment) (memo : IO.Ref (NameMap Bool)) (n : Name) :
    IO Bool := do
  if let some b := (← memo.get).find? n then return b
  memo.modify (·.insert n false)
  let b ← if n == ``Classical.choice then pure true else
    match env.find? n with
    | none => pure false
    | some ci => ci.getUsedConstantsAsSet.toList.anyM (dependsOnChoice env memo)
  memo.modify (·.insert n b)
  return b

#eval show CoreM Unit from do
  let env ← getEnv
  let names := env.header.moduleNames
  let memo ← IO.mkRef ({} : NameMap Bool)
  let cs := env.constants.fold (init := (#[] : Array (Name × ConstantInfo))) fun acc nm ci =>
    if nm.getRoot == `V14 then acc.push (nm, ci) else acc
  let mut bad := 0
  for (nm, ci) in cs do
    let modName := match env.getModuleIdxFor? nm with
      | some i => names[i.toNat]!.toString
      | none => "?"
    if isNoncomputable env nm then
      IO.println s!"NONCOMPUTABLE {modName} {nm}"
      bad := bad + 1
    for c in ci.getUsedConstantsAsSet.toList do
      if c.getRoot != `V14 then
        if ← dependsOnChoice env memo c then
          IO.println s!"CHOICE {modName} {nm} <- {c}"
          bad := bad + 1
  if bad == 0 then IO.println "CHOICE-OK" else IO.println s!"CHOICE-FAIL {bad}"
