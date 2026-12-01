---
name: feedback-qml-flat-nd-stand-ins
description: Rules may be added to the flat ND when they are derived in the focused stacked ND or GKN; the user leans to adopting focused stacked ND at the clean-up
metadata:
  type: feedback
---
Rules may be added to the flat ND when they would be derived in a focused stacked ND (one branch
of GKN) or in GKN itself: they are the flat calculus's stand-ins for structural reach that `⇑`
loses by popping the layer it came from.  Examples: (N) `up_name`, (N◇) `up_nameW`, (N_b) (bound
successor objects), and probably the loop rules.  For the end-state clean-up the user is "more and
more convinced" that the focused stacked ND should be adopted, where these become derived.

**Why:** ND rules that mirror GKN structural rules are acceptable, as LEM mirrors a
multi-succedent sequent (2026-12-01; §12.81 7-8 of docs/v12-modal-extensions.md).

**How to apply:** when a canonical-model obligation stalls in the flat ND, check whether it is
derivable in the stacked ND or GKN.  If it is, propose the rule as a stand-in rather than a
workaround, and list it in docs/v12-cleanup.md's stand-ins entry.  Related: [[feedback-qml-metatheory-priorities]], [[feedback-qml-follow-proven-paths]].
