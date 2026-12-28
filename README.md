# QML: quantified modal logic in Lean 4

A formalisation, in Lean 4 with Mathlib, of a quantified modal logic in which possible objects are
first-class: `◇_x φ` names a witness `x`, and there are modal types (`□A` for necessary objects,
`◇A` for possible ones).  Its sequents are trees: `ν` opens a new branch, `goto` moves along an
arrow, and the types mirror the operators (`ν.B`, `◇A`, `@t A`).  The scope is the modal cube:
the weak axioms T, D, B, 4 and 5 (conditions on the arrows) and, for each, strong laws about
objects: a strong surjective form (every object at an accessible world is the content of a
possible or necessary object here) and strong injective forms (strict injectivity, and the
weaker gluing), with pairing and extension beside them.  Each law is a flag, indexed by its
axiom.

## Results

For **every combination** of the axioms and strong laws:

* soundness, completeness, strong completeness and compactness (`QML_v14_Completeness`);
  canonicity (the canonical model of each system is a model of it); the model class is closed
  under isomorphism (`QML_v14_Iso`);
* cut elimination and the subformula property for the tree sequents; normalisation of natural
  deduction, with the subformula property for normal proofs;
* Craig interpolation: unconditional for the weak systems; with a strong law on, for sequents
  whose focus reaches every place of the context's tree;
* uniform substitution (`QML_v14_USubst`);
* conservativity over propositional modal logic, over first-order logic with empty domains, and
  over flat K (the original language: one list of variables, `□` and `◇_x` primitive); between
  systems, on the propositional fragment, the strong laws add no theorems.

Also:

* the map of the frame relations: which axioms and laws give which others, as derivable rules
  (`QML_v14_FlagMap`, `QML_v14_FlagMapRestr`), and the Barcan formulas for necessary and for
  possible objects, semantically and syntactically (`QML_v14_BarcanSem`, `QML_v14_Barcan`);
* strong surjective D for possible objects is strictly stronger than its instance at the unit
  type (a countermodel, `QML_v14_DStrict`);
* generalisation on constants for base constants at the root of the context's tree, with T and B
  off (`QML_v14_GenConst`; with T or B, or the focus below the root, it fails);
* for the weak systems without B and 5, a judgment at a linear context has a proof all of whose
  contexts are linear (`Proof.linear`, `Proof.linear_tree`).

Cut elimination, normalisation and Craig interpolation are also computable, choice-free
algorithms, and the proof library (everything imported to write proofs in the logic) is free of
`Classical.choice` (`scripts/choice_check14.lean`).  No `sorry` in the current development.

The current development is `QML/QML_v14_*.lean` (namespace `V14`).  The files `QML/QML_v13_*`,
`QML_v12m_*` and `QML_v12_*` are earlier developments, frozen for reference; older files in
`QML/` are legacy and contain `sorry`s and warnings.

## Proof tool

`web/` is a web page for writing derivations in the logic's natural deduction, with export to Lean
(`web/README.md`); it is live at https://josephkeir.github.io/QML/.  A Flat K mode gives the
original language with weak K only.

## Where to look

* `docs/v14-plan.md`: the design, decisions and status, step by step.
* `docs/writeup-notes.md`: the agreed framings, the map from axioms to frame conditions, the
  Barcan forms.
* `docs/web-tool-plan.md`: the proof tool.
* `docs/v12-metatheory-todo.md` §9: the metatheory list and what is left open (all optional).

## Building

The toolchain is pinned in `lean-toolchain`.  From the repository directory:

```
lake exe cache get
lake build QML.QML_v14_Completeness
```

`python scripts/qbuild.py` builds the current and frozen developments' top modules and reports
their errors, warnings and `sorry`s briefly; CI runs it with `--strict`, which also checks the
proof libraries for `Classical.choice`.  A plain `lake build` also builds the legacy files, which
are noisy.
