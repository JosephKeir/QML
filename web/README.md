# Proof tool for the quantified modal logic

A web page for writing derivations in the logic's tree-sequent natural deduction (Lean: `QML/QML_v14_Proof.lean`).
The logic has no name yet, so the page does not use the Lean development's version number.
Stages 1 (propositional), 2 (first order at base type) and 3 (modal types: necessary objects `□A`,
`ν.B`, `@t A`, products). Plan: `docs/web-tool-plan.md`.

## Commands (from this folder)

```
npm install        # once
npm run dev        # a local server with live reload; open the address it prints
npm test           # the tests (Vitest)
npm run build      # type-check and build into dist/
npm run preview    # serve the built dist/
npm run export-examples   # write the examples as Lean: ../QML/QML_v14_WebExamples.lean
```

**Export to Lean** (the button, or `src/export/lean.ts`) writes the derivation's last line as a
Lean `Proof` term against `QML/QML_v14_Export.lean`: a theorem as `theorem_` at `Ctx.root`, any other
line as `result`, at its own context with its hypotheses as `HypAt`s.  Check a downloaded file with
`lake env lean QML/Derivation.lean` from the repo.  CI builds the exported examples
(`QML_v14_WebExamples`, in qbuild's `TOP14`); a test fails if that file is out of date.  The
workflow `.github/workflows/web_ci.yml` runs `npm ci`, the type check, the tests and the build
whenever `web/` changes.

The built page uses JavaScript modules, so open it through a server (`npm run dev` or `npm run preview`),
not straight from disk.

URL parameters: `?example=N` opens example N (replacing the work kept in the browser), `&steps=1`
shows the steps of derived rules, `&rules` or `&rules=ID` opens the rule explanations.

## Layout

* `src/core/`: the object language (Lean's types, declared in full; later formers are rejected by
  the stage check), trees and arrows, well-formedness, lines and derivations.  No DOM.
* `src/rules/`: one module per group of rules; each rule applies to the cited lines and concrete
  parameters, and names the Lean constructor it mirrors.  `derived.ts`: the derived rules, as
  macros over the primitive ones.
* `src/core/edit.ts`, `serialize.ts`: deleting with dependents; saving and loading.
* `src/export/`: the Lean export, and the examples file.
* `src/check/`: rechecks a derivation line by line.
* `src/notation/`: the parser and the printer, apart from the logic.
* `src/ui/`: the panels, the line view, the tree picture, the composer.
* `src/examples.ts`: worked examples as rule scripts.
* `mockup/`: the first single-file mock-up, kept for reference (superseded).
