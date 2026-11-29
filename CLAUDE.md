# QML — quantified modal logic in Lean 4

Lean 4 + Mathlib formalisation of a quantified modal logic with first-class possible objects
(`◇_x` with named witnesses) and modal types. Toolchain pinned in `lean-toolchain` (v4.28.0).

## Where things are

- **Current development: `QML/QML_v12m_*.lean`, namespace `V12M`.** Generalised over
  `class ModalSys` (flags `T`, `Four`, `TStrongW`, `D`, `DStrongW`, `B`, `BStrong`, `BStrongW`,
  `FourStrong`, `FourStrongW`, `Five`, `FiveStrong`; used as `variable [ModalSys]`). Frames are
  arrow-indexed (`Frame.R : W → W → Sort v`; relational frames are the `Prop` case). Soundness
  holds for every flag; completeness, strong completeness and compactness for every flag
  combination without B (`[ModalSys.NoB]`, `QML_v12m_NoBComplete.lean`: the staged tree `Canon`
  without 4, the growing tree `GArrow` with 4 and any of its strong forms, and the cluster model
  `GArrow.cmodel` for 5 — so far K45 and KD45 with any lifts (without both, the hub: the world
  asked about on top of the cluster, `QML_v12m_GHubTruth`; strong 5 needs strong 4 there,
  `ModalSys.NoB.hubFiveS`) and S5 with any, `ModalSys.NoB.fiveCluster`;
  T and 5 prove 4's lifts, `QML_v12m_LiftT`; with T off the rule `Proof.five_refl`, U with objects,
  supplies what they need at reached worlds, `QML_v12m_SemRefl`, and with weak B proves them,
  `QML_v12m_LiftB`).
  `QML_v12m_CubeComplete.lean` states everything built as one set of theorems for
  `[ModalSys.CubeSys]`, S5 with `B` and strong B on included (`completenessCube`, `ModalSys.S5_cube`,
  `ModalSys.S5Strong_cube`), and KB5 and KDB5 with weak B (`ModalSys.KB5_cube`, `ModalSys.KDB5_cube`:
  the root's self-edge, `QML_v12m_GLoop*`, `QML_v12m_GCluLoop`), each with any of 4's lifts
  (`ModalSys.KB5NoLift_cube`, `ModalSys.KDB5NoLift_cube`). B with 4 off
  (`[ModalSys.NoFour]`, which includes `ModalSys.WCoh`; T, D and B each in either strength;
  strong B for rows 1–2 and, with `BStrongW`, rows 3–4) is complete for **every presented
  context** with a fresh presentation
  (`BArrow.completenessB_presented`), with strong completeness and compactness
  (`BArrow.strong_completenessB`, `BArrow.compactnessB`), via the arrow-based canonical model
  (`QML_v12m_B*.lean`: network construction, `BData`, truth lemma, `BFlat` for flattening a
  presentation).
- `QML/QML_v12_*.lean` (namespace `V12`) is the K-only version, kept untouched until the
  generalised files supersede it.
- Older files (`QML_Full_v8.lean`, `Soundness2.lean`, `SemanticsGeneral2.lean`, …) are legacy and
  carry their own sorries and warnings; ignore them unless asked.
- **Roadmap: `docs/v12-roadmap.md`** — what is done and the order of work; start there.
- **Clean-up jobs: `docs/v12-cleanup.md`** — the one record of deferred clean-up; add to it whenever
  a duplicate, temporary scope or superseded route is left behind.
- Design notes: `docs/v12-modal-extensions.md` (per-axiom design, status, decisions and rejected
  alternatives — read before changing modal machinery), `docs/v12-arrow-canonical.md` (draft:
  the arrow-based canonical model proposed for B and 5) and `docs/v12-metatheory-todo.md`.
- **Working notes: `docs/claude-memory/`** — a copy of the local Claude sessions' memory (index
  `MEMORY.md`; read `project_qml_current_position.md` first, then the `feedback_*` notes, which
  record the user's design preferences).  Notes about Windows tooling (perl, olean crashes,
  `lake` and the working directory) don't apply in the cloud.

## Cloud sessions (Claude Code on the web)

- The environment's setup script installs elan in `/opt/elan` and warms `/opt/qml-warm` with
  Mathlib's cache; `scripts/cloud_session_start.sh` (a SessionStart hook) copies the packages into
  the fresh clone.  The project's own modules still compile on first use, so build only the
  modules you need.
- The Lean LSP tools aren't available; use `python3 scripts/qbuild.py`.
- Auto-memory doesn't survive a cloud VM.  Record status in `docs/claude-memory/` instead
  (above all `project_qml_current_position.md`), and say so when reporting back.

## Standing constraints

- **Never modify, stage or commit `QML/InterestingTheoremsv12.lean`** — it is the user's own
  untracked work.
- **Presented contexts are the real ones.** State metatheorems for `Ctx.Presented`; extra
  generality is a bonus, not a goal.
- **Prefer admissibility to new proof rules.** Add a rule only when an axiom genuinely needs one.
- **The proof library stays constructive.** Whatever is imported for writing object-language proofs
  (`QML_v12m_ProofLib` and its imports) is computable and free of `Classical.choice`; classical
  reasoning belongs to the metatheory and the semantics.  Watch for Mathlib `simp` lemmas, `Exists.choose`
  on propositions, and `cases` on cyclic address equations (use `injection` first).
- Keep `QML_v12m_*` sorry-free. If a `sorry` is unavoidable mid-task, say so and record it in the
  docs; never leave one unreported.
- Commit only when asked. Commit messages end with
  `Co-Authored-By: Claude Opus <noreply@anthropic.com>`.

## Building

- **Prefer `python scripts/qbuild.py [Short ...]`** (e.g. `qbuild.py SemBack Proof`; no argument =
  the v12m top modules): errors cut to a few lines (`-n N` for more), v12m warnings only, plus
  v12m `sorry`s, lines over 100 characters and a one-line summary.  Goals beyond the cut: the Lean
  LSP tools (`lean_goal`, `lean_diagnostic_messages`).  CI (`.github/workflows/lean_action_ci.yml`)
  runs `qbuild.py --strict`, which also fails on a v12m `sorry` or long line, and on
  `Classical.choice` or `noncomputable` anywhere in `QML_v12m_ProofLib`'s import closure
  (`scripts/choice_check.lean`); new top modules go in `TOP` there.
- Run `lake build <module>` (e.g. `lake build QML.QML_v12m_Soundness`) **from the repo directory**.
- **Never `lake --dir=...`**: elan picks the toolchain from the current directory, so from elsewhere
  it downloads the wrong Lean and recompiles dependencies into `.lake/packages`.
- A full `lake build` also rebuilds the noisy legacy files; prefer a targeted module. Background
  build logs can be truncated at the front — confirm v12m results with a targeted build, per-file
  diagnostics, or a source `grep` for `sorry`, not from a filtered log.

## Conventions

- Mirror an existing construction when building a parallel one (e.g. `Term.realise` follows
  `Term.collapse`; WFF machinery follows the `Term` version) — it avoids rediscovering the same
  termination and elaboration problems.
- Addresses (`VarSymb`) are a root plus steps, innermost step last; projections (`fst`, `snd`,
  `here`) versus level steps (`box`, `dia`, `keep`). Views: `Γ.boxIn`, `Γ.diaIn x`.
- Lines are limited to 100 characters (linter).
