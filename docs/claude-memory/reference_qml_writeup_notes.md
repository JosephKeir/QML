---
name: reference-qml-writeup-notes
description: docs/writeup-notes.md holds the write-up framings agreed with the user (axioms = arrow operations + transport maps, strong = onto; why ⇑; B's domains)
metadata:
  type: reference
---

`docs/writeup-notes.md` (started 2026-12-07) collects framings the user wants in the eventual write-up.
Add new ones there, with a pointer to the spec/design section holding the argument.  Main entry: a modal
system is a set of arrow operations, its object content is transport of domains along them, strong forms
are surjectivity; D the principled exception (user: "close to a design I originally envisioned"; may
guide a Lean coding of `ModalSys` once `⇑A` is a type).  Related: [[project-qml-b-domains-split]],
[[feedback-qml-strong-forms-pattern]].
