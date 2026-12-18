---
name: feedback_qml_logic_name
description: Don't call the logical system "V14" in reader-facing text; it needs a proper name (open as of 2026-12-18)
metadata:
  type: feedback
---

The logic should not be called "V14" (user, 2026-12-18): V14 is the Lean development's version
number, not the system's name. A proper name is still to be chosen.

**Why:** readers of the web tool and the write-up meet the logic, not the repo's history.

**How to apply:** in reader-facing text (the web page, write-up, explanations) say "the logic"
until a name is chosen; Lean module names (`QML_v14_*`) and internal ids may stay. See
`docs/web-tool-plan.md` §6. Related: [[reference_qml_writeup_notes]].
