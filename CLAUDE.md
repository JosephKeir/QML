# QML — quantified modal logic in Lean 4

Lean 4 + Mathlib formalisation of a quantified modal logic with first-class possible objects
(`◇_x` with named witnesses) and modal types. Toolchain pinned in `lean-toolchain` (v4.28.0).

## Where things are

- **Current development: `QML/QML_v14_*.lean`, namespace `V14`** (branch `wip/v14`).  Tree
  sequents with `ν` (a new branch, the focus staying), `goto` along arrows, and types that mirror
  the operators (`ν.B`, `◇A`, `@t A`); everything bound at the root, pieces reached by `goto`s.
  Flags in `class ModalSys` (`QML_v14_Symbols`): the weak axioms `T`, `D`, `B`, `Four`, `Five`
  (they close the tree's arrows, `Tree.Arrow`); the strong laws `onto m k` and `inj m k`, indexed
  by axiom `k` (edge = K, loop = T, conv = B, ser = D, comp = 4, eucl = 5) and half `m` (`box`,
  `dia`), each gated by its axiom: value pairs for K/T/B (`Tree.ArrowK`), lifts for 4/5 (`Tree.LiftK`),
  D's rows at `ser` (some successor, from `¬ν¬`: `WFF.serD`; V13's strong D is strong surjective D
  at `𝟙`, `onto dia ser`, derived in `QML_v14_StrongD`).  Every strong law is an axiom (`LawInst`,
  one rule `law`).  Terms: *strong surjective X* = `onto` row, *strong injective X* = `inj` row;
  *naming* = strong surjective K for possible objects (`docs/writeup-notes.md` §0).
  - Proved for **every flag combination**: soundness, completeness, strong completeness and
    compactness (`QML_v14_Completeness`: `completeness`, `strong_completeness`, `compactness`),
    cut elimination (`QML_v14_SeqCut`), the subformula property (`QML_v14_Subformula`),
    normalisation of natural deduction (`QML_v14_NormalSeq`, `Proof.normalD`: normal proofs as
    their own types, `QML_v14_Normal`; reductio on any formula) with the subformula property
    (`QML_v14_NormalSub`, `Proof.normal_subformula`).
    Cut elimination and Craig are also computable, choice-free algorithms (`Der.cutElimD`,
    `Proof.cutFreeD`, `Proof.craigD`; plan §8 item 9).
  - Conservative over propositional modal logic (`QML_v14_ConsModal`, `PForm.proves_iff`), over
    first-order logic with empty domains (`QML_v14_ConsFO`, `WFF.foProves_iff`), and over flat K
    (one list of variables, `□`/`◇_x` primitive, V12's types; `QML_v14_ConsFlat`,
    `FForm.proves_iff`), semantically.  Between systems, on the propositional fragment
    (`QML_v14_ConsSys`): more weak axioms, more theorems; the strong laws are conservative.
  - Generalisation on constants (`QML_v14_GenConst`, `Proof.genConst`), semantically: base
    constants at the root of the context's tree, T and B off (the scope is forced).
  - **Proofs** (`Proof`, `Der`) take hypotheses at places of the conclusion's tree (`HypAt`), so
    every term is a real proof (plan §8 item 8).  Natural deduction is one type, `Pf` (a board,
    a place on it, hypotheses at places of the board); `Proof` is `Pf` at a context, and
    `Proof.Img` (`QML_v14_ProofImg`) reads hypotheses at their own contexts onto the board, for the
    metatheory (plan §7.2s).  `Der.Raw` (the sequents) and `Normal.Raw` stay internal.
  - **Craig** (`QML_v14_CraigMain`: `Der.craig`, `Proof.craig`): unconditional for the weak
    systems; with any strong law on, the focus must reach every place of the context's tree (a
    restriction accepted by the user, `docs/v14-plan.md` §7.2k).
- **Web proof tool: `web/`** (plan `docs/web-tool-plan.md`; TypeScript, Vite, Vitest; `npm test`).
  Stages 1 (propositional), 2 (first order at `base`), 3 (modal types: `ν.B`, `@t A`, `□A`,
  products) and 4 (`◇A`, `≡`, the strong laws).  Its Lean export targets
  `QML/QML_v14_Export.lean`; the worked examples are exported to `QML/QML_v14_WebExamples.lean`
  (generated: `npm run export-examples`).  **Flat K mode** (`web/src/flat/`, plan §13): V12's
  language and weak K, exported to V12's calculus through `QML/QML_v14_FlatExport.lean`, examples
  in `QML/QML_v14_FlatExamples.lean`.
- **Plan: `docs/v14-plan.md`** — design, decisions and status, step by step (§7.2a–q are the
  port's steps; start from the end).  **Write-up notes: `docs/writeup-notes.md`** — agreed
  framings, the flag-dependency map (§11) and the Barcan forms (§12).
- `QML/QML_v13_*.lean` (namespace `V13`) is the stacked core, frozen as V14's reference.
  `QML/QML_v12m_*.lean` (namespace `V12M`) is the previous generalised development and
  `QML/QML_v12_*.lean` (namespace `V12`) the K-only version; both frozen.  Their roadmap is
  `docs/v12-roadmap.md`; design notes `docs/v12-modal-extensions.md`,
  `docs/v12-arrow-canonical.md`.
- Older files (`QML_Full_v8.lean`, `Soundness2.lean`, `SemanticsGeneral2.lean`, …) are legacy and
  carry their own sorries and warnings; ignore them unless asked.
- **Clean-up jobs: `docs/v12-cleanup.md`** — the one record of deferred clean-up (all versions);
  add to it whenever a duplicate, temporary scope or superseded route is left behind.
- Metatheory to do: `docs/v12-metatheory-todo.md` (§9 is the list carried over to V14).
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
- **Presented contexts are the real ones.** In V14 presentedness is structural: every writable
  `Ctx` counts, including ones with a nontrivial tree and the focus below the root, so a side
  condition on contexts is a real restriction and must be reported as one.  (V12m: state
  metatheorems for `Ctx.Presented`.)
- **Prefer admissibility to new proof rules.** Add a rule only when an axiom genuinely needs one.
- **The proof library stays constructive.** Whatever is imported for writing object-language proofs
  (V14: the import closure checked by `scripts/choice_check14.lean`; v12m: `QML_v12m_ProofLib`;
  V13: `QML_v13_Proof`) is computable and free of `Classical.choice`; classical
  reasoning belongs to the metatheory and the semantics.  Watch for Mathlib `simp` lemmas, `Exists.choose`
  on propositions, and `cases` on cyclic address equations (use `injection` first).
- Keep `QML_v14_*`, `QML_v13_*` and `QML_v12m_*` sorry-free. If a `sorry` is unavoidable
  mid-task, say so and record it in the docs; never leave one unreported.
- Commit only when asked. Commit messages end with the `Co-Authored-By:` line the Claude Code
  harness specifies for the current model (user, 2026-12-15: stick with the harness's version).

## Building

- **Prefer `python scripts/qbuild.py [Short ...]`** (e.g. `qbuild.py 14/CraigMain`, `13/Lower`,
  or a v12m short name like `SemBack`; no argument = the v12m, v13 and v14 top modules): errors cut
  to a few lines (`-n N` for more), warnings from those versions only, plus their `sorry`s, lines
  over 100 characters and a one-line summary.  Goals beyond the cut: the Lean LSP tools
  (`lean_goal`, `lean_diagnostic_messages`).  CI (`.github/workflows/lean_action_ci.yml`) runs
  `qbuild.py --strict`, which also fails on a `sorry` or long line, and on `Classical.choice` or
  `noncomputable` in a proof library's import closure (`scripts/choice_check.lean`,
  `choice_check13.lean`, `choice_check14.lean`).  New top modules go in `TOP`, `TOP13` or
  `TOP14` there.
- Run `lake build <module>` (e.g. `lake build QML.QML_v14_Completeness`) **from the repo
  directory**.
- **Never `lake --dir=...`**: elan picks the toolchain from the current directory, so from elsewhere
  it downloads the wrong Lean and recompiles dependencies into `.lake/packages`.
- A full `lake build` also rebuilds the noisy legacy files; prefer a targeted module. Background
  build logs can be truncated at the front — confirm results with a targeted build, per-file
  diagnostics, or a source `grep` for `sorry`, not from a filtered log.

## Conventions

- Mirror an existing construction when building a parallel one (e.g. `Term.realise` follows
  `Term.collapse`; WFF machinery follows the `Term` version) — it avoids rediscovering the same
  termination and elaboration problems.
- V14 addresses (`Addr`) are a root plus steps (`fst`, `snd`, `app w`, `at w`, `dia w`); where an
  address lives is syntactic (`Step.to`: `app` stays at the holder, `at w`/`dia w` land at `w`).
  Positions are lists of branch numbers, nearest branch first.
- v12m addresses (`VarSymb`) are a root plus steps, innermost step last; projections (`fst`,
  `snd`, `here`) versus level steps (`box`, `dia`, `keep`). Views: `Γ.boxIn`, `Γ.diaIn x`.
- Lines are limited to 100 characters (linter).
