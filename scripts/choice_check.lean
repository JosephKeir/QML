import QML.QML_v12m_ProofLib

/-!
The proof library is computable and free of `Classical.choice` (user, 2026-11-29).

Run by `scripts/qbuild.py --strict` (as `lake env lean scripts/choice_check.lean`).  Over every
declaration of the `V12M` namespace in `QML_v12m_ProofLib`'s import closure it reports
* a *root*: a declaration that uses, directly, a constant outside `V12M` that depends on
  `Classical.choice` (a Mathlib `simp` lemma, `Exists.choose`, `Classical.propDecidable`, …);
* a `noncomputable` definition.
It prints `CHOICE-OK` when there is neither, and `CHOICE-FAIL` otherwise.

`known` lists the offenders awaiting their fix (each a clean-up entry in `docs/v12-cleanup.md`,
"The syntax computable"); they are reported as `KNOWN`, and only others fail the check.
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

/-- Allowed until the layer redesign retires `SubstStack` (docs §12.71): the composition of
    substitutions' homes decides a level's fit classically (`Subst.compO`). -/
def known : List Name :=
  [`V12M.Subst.compO, `V12M.Subst.compO_some, `V12M.Subst.compStackC, `V12M.Subst.compStack,
    `V12M.Subst.comp]

#eval show CoreM Unit from do
  let env ← getEnv
  let names := env.header.moduleNames
  let memo ← IO.mkRef ({} : NameMap Bool)
  -- the fold keeps the stack shallow (a `toList` of the constant map overflows it on Windows)
  let cs := env.constants.fold (init := (#[] : Array (Name × ConstantInfo))) fun acc nm ci =>
    if nm.getRoot == `V12M then acc.push (nm, ci) else acc
  let mut bad := 0
  for (nm, ci) in cs do
    if known.any (·.isPrefixOf nm) then
      if isNoncomputable env nm then IO.println s!"KNOWN {nm}"
      continue
    let modName := match env.getModuleIdxFor? nm with
      | some i => names[i.toNat]!.toString
      | none => "?"
    if isNoncomputable env nm then
      IO.println s!"NONCOMPUTABLE {modName} {nm}"
      bad := bad + 1
    for c in ci.getUsedConstantsAsSet.toList do
      if c.getRoot != `V12M then
        if ← dependsOnChoice env memo c then
          IO.println s!"CHOICE {modName} {nm} <- {c}"
          bad := bad + 1
  if bad == 0 then IO.println "CHOICE-OK" else IO.println s!"CHOICE-FAIL {bad}"
