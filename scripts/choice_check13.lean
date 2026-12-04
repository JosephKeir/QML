import QML.QML_v13_Proof
import QML.QML_v13_EqH
import QML.QML_v13_Derived
import QML.QML_v13_Leibniz
import QML.QML_v13_SeqND

/-!
The V13 proof library (`QML_v13_Proof` and its imports: syntax, substitution, the stacked ND) is
computable and free of `Classical.choice`, as `scripts/choice_check.lean` checks for v12m.

Run by `scripts/qbuild.py --strict` (as `lake env lean scripts/choice_check13.lean`).  Over every
declaration of the `V13` namespace in `QML_v13_Proof`'s import closure it reports a declaration
that uses, directly, a constant outside `V13` that depends on `Classical.choice`, and a
`noncomputable` definition.  It prints `CHOICE-OK` when there is neither, and `CHOICE-FAIL`
otherwise.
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
    if nm.getRoot == `V13 then acc.push (nm, ci) else acc
  let mut bad := 0
  for (nm, ci) in cs do
    let modName := match env.getModuleIdxFor? nm with
      | some i => names[i.toNat]!.toString
      | none => "?"
    if isNoncomputable env nm then
      IO.println s!"NONCOMPUTABLE {modName} {nm}"
      bad := bad + 1
    for c in ci.getUsedConstantsAsSet.toList do
      if c.getRoot != `V13 then
        if ← dependsOnChoice env memo c then
          IO.println s!"CHOICE {modName} {nm} <- {c}"
          bad := bad + 1
  if bad == 0 then IO.println "CHOICE-OK" else IO.println s!"CHOICE-FAIL {bad}"
