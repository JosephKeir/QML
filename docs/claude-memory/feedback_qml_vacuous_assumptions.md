---
name: feedback-qml-vacuous-assumptions
description: "QML scope classes can silently contradict flag hypotheses (FourOff ⊇ NoOpt vs upOn); check satisfiability of a lemma's class + flag assumptions before building on them"
metadata:
  node_type: memory
  type: feedback
  originSessionId: 855c7799-e9d7-4d72-8de9-f04e1c554942
  modified: 2026-12-02T00:06:45.395Z
---

Before stating a construction under a scope class (e.g. `[ModalSys.FourOff]`) together with a flag
hypothesis (e.g. `hU : ModalSys.upOn = true`, `hwa : arrowWit = true`), check that the class's
parents do not contradict the flag. `FourOff` extends `WCoh` extends `NoOpt` (`Opt = false`), while
`upOn`/`arrowWit` force `Opt = true`; OB's whole network layer (R2 to OBLimit, 2026-12-01) was built
under that contradiction and typechecked anyway (found at E4, §12.94).

**Why:** Lean accepts proofs under inconsistent assumptions, so vacuity shows up only when someone
tries to instantiate the class (e.g. at the completeness theorem). Weeks of work can be silently
empty.

**How to apply:** when a new file mixes a borrowed scope class with a flag hypothesis, trace the
class's `extends` chain (grep `class ModalSys.X`) for `NoOpt`/`UpOff`/flag-false fields, or try
`example (hU : upOn = true) [X] : False` early. Prefer the narrowest class (just the field
needed, e.g. `Four = false`). Related: [[project-qml-current-position]].
