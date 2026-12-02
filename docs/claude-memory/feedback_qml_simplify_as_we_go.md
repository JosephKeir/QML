---
name: feedback-qml-simplify-as-we-go
description: "In the V13 rework, actively look for simplifications (dropping machinery that is no longer needed) and take them"
metadata:
  node_type: memory
  type: feedback
  originSessionId: 855c7799-e9d7-4d72-8de9-f04e1c554942
  modified: 2026-12-02T15:52:14.544Z
---

During the V13 stacked-core rework, simplifications like dropping annotations from term types
(D14) are welcome; look for such opportunities as we go, not only when asked.

**Why:** user, 2026-12-02, after D14: "any simplifications like this are welcome and we should
look for that kind of opportunity as we go along" — the condition is that the dropped thing is
genuinely not needed (keep it if a rule or the semantics reads it).

**How to apply:** when porting a v12m construction, ask what it was for and whether V13's design
(computed items, entries carrying contexts, relational semantics, ≡ defined) makes it redundant.
Take the simplification, record it as a spec decision (D-number) with the reason, and say so in
the report so the user can veto. Related: [[feedback-qml-principled-over-minimal]].
