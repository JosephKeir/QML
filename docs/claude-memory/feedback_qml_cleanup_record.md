---
name: feedback_qml_cleanup_record
description: Record every deferred clean-up job in docs/v12-cleanup.md (the single list), not only in scattered section notes
metadata:
  type: feedback
---

Every clean-up job (duplicate, temporary scope/hypothesis, superseded route, rename) goes into
`docs/v12-cleanup.md` when it arises, with a pointer to the section where it was found.

**Why:** the user (2026-11-22) was keen to move on to new work "as long as we can keep a good
record somewhere of all the cleanup jobs"; before that they were scattered through
docs/v12-modal-extensions.md.

**How to apply:** when a build leaves something for "the clean-up", add a line to the right
section of docs/v12-cleanup.md in the same commit; strike items through when done.
See [[project_qml_current_position]].
