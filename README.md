# QML: quantified modal logic in Lean 4

A work-in-progress formalisation, in Lean 4 with Mathlib, of a quantified modal logic in which
possible objects are first-class: `◇_x φ` names a witness `x`, and there are modal types (`□A` for
necessary objects, `◇A` for possible ones).  Its sequents are trees: `ν` opens a new branch,
`goto` moves along an arrow, and the types mirror the operators (`ν.B`, `◇A`, `@t A`).  The scope
is the modal cube: the weak axioms T, D, B, 4 and 5, and for each a strong surjective and a strong
injective form.

## Status

All of this is research code and still changing.  For **every combination** of the axioms and
strong laws:

* soundness, completeness, strong completeness and compactness;
* cut elimination and the subformula property; normalisation of natural deduction, with the
  subformula property for normal proofs;
* Craig interpolation: unconditional for the weak systems; with a strong law on, for sequents
  whose focus reaches every place of the context's tree;
* conservativity over propositional modal logic, over first-order logic with empty domains, and
  over flat K (the original language: one list of variables, `□` and `◇_x` primitive).

Cut elimination and Craig interpolation are also computable, choice-free algorithms.

The current development is `QML/QML_v14_*.lean` (namespace `V14`, branch `wip/v14`).  The files
`QML/QML_v13_*`, `QML_v12m_*` and `QML_v12_*` are earlier developments, frozen for reference;
older files in `QML/` are legacy and contain `sorry`s and warnings.

## Proof tool

`web/` is a web page for writing derivations in the logic's natural deduction, with export to Lean
(`web/README.md`).  A Flat K mode gives the original language with weak K only.

## Where to look

* `docs/v14-plan.md`: the design, decisions and status, step by step.
* `docs/writeup-notes.md`: the agreed framings, the map from axioms to frame conditions, the
  Barcan forms.
* `docs/web-tool-plan.md`: the proof tool.

## Building

The toolchain is pinned in `lean-toolchain`.  From the repository directory:

```
lake exe cache get
lake build QML.QML_v14_Completeness
```

`python scripts/qbuild.py` builds the current and frozen developments' top modules and reports
their errors, warnings and `sorry`s briefly; CI runs it with `--strict`.  A plain `lake build` also
builds the legacy files, which are noisy.
