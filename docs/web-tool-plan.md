# A web tool for writing V14 proofs — plan

*(Started 2026-12-18; `docs/v14-plan.md` §8 item 7 is the summary and points here.)*

The aim is an academic tool for building derivations in V14's calculus by hand. It should help
people try the system, which has drifted from what readers know. Presentation matters less than
correctness. The first stage is propositional, but every part is designed for the whole logic, so
later stages add cases rather than rebuild.

## 1. Decisions so far

* *(User, 2026-12-18.)*
  * **Propositional first**, with the design ready for the general case.
  * **Signature panel** at the top. It has function symbols and relation symbols, each with an
    arity, and a note:
    * for a constant, take a nullary function symbol;
    * for a propositional constant, take a nullary relation symbol.

    In stage 1 only nullary relation symbols can be entered. The rest is shown, disabled.
  * **System panel** below it. It lists K, T, D, B, 4 and 5, each with its strong rows under it.
    Weak K is always on and has no checkbox; every other entry is selectable.
  * **Derivation area** below the system panel.
    * Each line is a tree sequent, laid out as in `docs/tree-nd-layout.tex` (V14 has no walk, so
      there are no walk arcs). The tree is on the left, with numbered nodes. The hypotheses (and,
      later, variable declarations) sit at their nodes. The focus node is highlighted, and the
      focus row carries `⊢ φ`, the rule and the lines it cites.
  * **Forward lines only.** Every new line follows from earlier lines by a rule, Lemmon/Fitch
    style. There is no goal-directed mode and no open lines.
  * **`goto t φ` is written `@t φ`.** It mirrors the type `@t A`, as types mirror operators, and
    hybrid logic's satisfaction operator.
    * `ν_m` stays.
    * Bound branches are boxed numerals (`▢0`), free nodes plain numerals (write-up §6, §8).
    * `□`, `◇` are shown where `ν` at the focus is followed straight away by `@▢0`.
  * **Strong rows are shown greyed out in stage 1.** They concern objects only, so they change
    nothing propositionally (`QML_v14_ConsModal`). A note says so.
  * **The code lives in `web/` in this repo**, as a TypeScript static page that can be published
    through GitHub Pages later.
* *(Claude's defaults; open to change.)*
  * TypeScript built with Vite. No UI framework at first, since the page is small; revisit if the
    UI grows.
  * Unit tests with Vitest.
  * The page's own checker is the authority for feedback; Lean export is a later stage (§6).

## 2. The system panel

* **Strong rows.** Every axiom has the same four rows, as in Lean's `ModalSys.onto`/`inj` with
  `m ∈ {box, dia}`. Each row is gated by its axiom: it is enabled only when that axiom is on.
  The rows are:
  * strong surjective X, for necessary objects (`onto box`);
  * strong surjective X, for possible objects (`onto dia`);
  * strong injective X, for necessary objects (`inj box`);
  * strong injective X, for possible objects (`inj dia`).

  Never write a bare "strong X" (write-up §0).
* **K's rows have names.** Strong surjective K for possible objects is *naming*; for necessary
  objects it is *comprehension*.
* **What each axiom's rows act on.**
  * K, T, B: value pairs (`Tree.ArrowK`).
  * 4, 5: lifts (`Tree.LiftK`).
  * D: "some successor" (`Kind.ser`, the laws read under `¬ν¬`).

  A short hover note on each row says which. The flag-map results (writeup §11) could be shown as
  hints, e.g. "implied by …". That is optional and comes later.
* **Effect on the calculus.**
  * The weak axioms decide the tree's arrows (`Tree.Arrow`):
    * up a branch, always;
    * T: loops;
    * B: converses;
    * 4: composites;
    * 5: Euclidean steps.
  * D adds a rule (§3).
  * In stage 1 no layer is frozen, so B's and 5's `Free` conditions always hold.
  * Arrows are computed as the closure of the tree's edges under the flags in force.

## 3. Stage 1: the calculus on the page

Formulas are atoms (nullary relation symbols), `⊤`, `⊥`, `∧`, `∨`, `→`, `ν_m φ` and `@t φ`. `¬φ`
is `φ → ⊥`; `□φ` is `ν_f @▢0 φ` with `f` the focus; `◇φ` is `¬□¬φ`. A node in a formula is a free
node number or a bound index.

* **One node registry per derivation.**
  * Every node gets a global number when first made: the root is 0 and new nodes take unused
    numbers. Its parent is then fixed.
  * Every line's tree is a downward-closed set of registered nodes, so any two lines' trees join
    by union.
  * Lean numbers branches by `bd`. The tool's numbers are free, and export renumbers them (§6).
* **A line** holds:
  * a tree;
  * hypotheses, each a formula at a node of the tree (`HypAt`);
  * the focus;
  * the conclusion;
  * the rule and the lines it cites.
* **Weakening is explicit** (user, 2026-12-18), as in Lean, where `imp_elim` and the other
  rules with several premises take one context and `use` weakens.
  * Rules with several premises (`∧I`, `→E`, `∨E`) need the same tree and the same hypotheses.
  * A start line (`hyp`, `⊤I`, `LEM`) may begin in a larger context: another line's, plus nodes
    and hypotheses. This is the usual way to make lines meet.
  * The rule `W` (`use`) weakens a line: another line's context, a node, more hypotheses.
  * Other rules keep the premise's tree. `νE` targets, `@I` sources and `⊥E` nodes must already
    be in it.
  * Permutation and contraction need no rule, since hypotheses form a set.
* **The rules,** Lean's `Proof` constructors in their stage-1 cases.
  * `hyp`: a hypothesis `φ` at node `n`, giving `⊢ φ` with the focus at `n` (`ax`), in a
    context of the user's choice.
  * `⊤I`; `∧I`, `∧E₁`, `∧E₂`; `∨I₁`, `∨I₂`; `→E`; `LEM` (the formula is asked for).
  * `∨E` and `→I` discharge hypotheses at the focus.
  * `⊥E` is global. From `⊢ ⊥` at any focus it gives any `φ`, at any node of the same tree
    (`bot_elim`).
  * `νI` closes a leaf `c`, a child of `m`, into `ν_m φ`; `c` becomes `▢0` and the focus stays.
    * Eigen-condition: the focus is not `c`, and no hypothesis sits at `c` or mentions it. The
      premise's hypotheses lie in the conclusion's tree (`nu_intro`). The tool checks this and
      shows it when it fails.
  * `νE`: from `⊢ ν_m φ` and an arrow `m → l` of the tree, `⊢ φ[▢0 := l]` (`nu_elim`). The tool
    lists the `l` the system allows.
  * `@I`: a line focused at `t` gives `⊢ @t φ` at the focus `f`, when `f → t` is an arrow
    (`goto_intro`). `@E` is the converse (`goto_elim`).
  * `D` (when D is on) removes a leaf `c`, a child of `m`. The premise holds `⊢ χ`; `χ` and the
    hypotheses do not mention `c` (`D_open`).
* **Derived rules** are offered as macros that expand to primitive lines, which can be shown or
  hidden:
  * `□I` (`νI` then `@I`), `□E` (`νE` then `@E`), and their `◇` versions;
  * `¬I`/`¬E`, RAA.
* **Input.**
  * Formulas are typed in ASCII: `T`, `F`, `&`, `|`, `->`, `~`, `[]`, `<>`, `nu_m`, `@t`, with
    `#0` for `▢0`. Symbol buttons are also offered.
  * The tool computes a rule's conclusion from the cited lines and the parameters it asks for:
    the extra disjunct, the target `l`, the `⊥E` formula. So the user picks lines, then a rule.
* **Display.**
  * The tree is drawn as SVG with node 0 at the bottom. The focus node is filled.
  * A move (the arrow a rule uses: `νE`, `@I`, `@E`) is drawn as an arrow over the tree. It is
    straight along an edge, or wherever the segment is clear of other nodes, and curved
    otherwise. T's arrow is a loop. The tree's edges themselves are plain lines.
  * Hypotheses are listed per node, as rows beside the tree.
  * Variable declarations get their place in each row now (`(variables ; hypotheses)`, as the
    layout has), empty in stage 1.
* **Saving.** A derivation is a JSON document: signature, system, nodes, lines. It is kept in
  local storage and can be exported to and imported from a file. A URL fragment could follow
  later.

## 4. Architecture: built for the general case

Separate packages under `web/src`, with dependencies in one direction:

* `core/` (pure TypeScript, no DOM), mirroring the Lean names.
  * `Signature`, with arities.
  * `ModalSys` (all flags, strong rows included).
  * `Tree` and `Layer`:
    * a `Layer` has `entries`, `slots`, `opened` and `frozen`, as in Lean, empty in stage 1;
    * `Arrow` is closed under the flags, with `Free` respected.
  * `Ty`, `Term`, `WFF` with every former. Stage 1 builds only some of them; the rest are
    rejected by a stage check, not missing from the types.
  * Locally nameless nodes: bound indices plus free node numbers, as in Lean's `Pos`/`WRef`.
* `rules/`: one module per rule, each a function from premises plus parameters to a conclusion or
  an error. A registry lists them, keyed by stage and gated by flags. New stages add modules.
* `check/`: rechecks a whole derivation, line by line. This is used on load and before export.
* `notation/`: a parser and a printer, kept apart from the logic. Swapping notations, e.g. to try
  handwritten forms, touches only this package.
* `ui/`: the panels, the line view, the tree SVG and rule selection.
* `export/` (later): a Lean file.

## 5. Stages

1. **Propositional:** §3 in full, every weak system, strong rows greyed out.
2. **First order at base type:**
   * function symbols and relation symbols of any arity;
   * `=` with its rules;
   * `∀`/`∃` at `base`, with variable declarations at nodes (`entries`).
3. **Modal types:** `ν.B`, `@t A`, `□A`; terms with addresses (`app`, `at`); `∀`/`∃` at those
   types.
4. **Possible objects and the strong laws:**
   * `◇A`, `◇⁰`, `◇_x`;
   * `≡` and Leibniz;
   * the strong rows enabled (`law`), with frozen layers (terms' own `ν`).

Each stage lifts the stage check and adds rule modules. The data types stay as they are.

## 6. Open items

* **Lean export.** Done: §8 step 3. It writes a Lean file whose `Proof` term `lake` checks.
  * Positions must be renumbered to Lean's `bd` order. Every tree in a derivation is built by
    `Ctx.nu` in some order, so numbering by first appearance should match; this needs checking.
    Failing that, renumber through maps (`QML_v14_SeqMap`).
  * When to do it: end of stage 1, or later?
* **Rule selection UI:** pick the lines, then the rule, or the reverse. To settle on a mock-up.
* **Examples library.** For instance the K axiom, `□p → □□p` in 4, `p → □◇p` in B, and the
  layout's examples.
* **Notation details:** ASCII forms and the hover text for strong rows.
* **Rule explanations** (user, 2026-12-18). What each rule does, kept off the main screen: an
  optional side panel or a separate page. The palette's hover text stays as the short form.
* **Term lines for the first-order stages** (user's idea, 2026-12-18).
  * A term is placed at a node by a small derivation of its own, mirroring the formula lines:
    `⊢ t : A` at a node, in a context.
  * Once derived, the term is offered to the rules that take one, with a mark on the tree
    showing it is there.
  * In Lean the rules that take a term are `all_elim`, `ex_intro`, `eq_intro` and `eq_elim`.
    Each takes a `Term σ Γ.toView T`, a term at the focus's view. `eq_elim`'s terms come from
    its premise `s = t`, so only the first three need a term line.
  * Term formation becomes nontrivial at stage 3 (modal types, `app` and `at` addresses), so
    term lines pay off most there.

## 7. Mock-up (2026-12-18)

`web/mockup/index.html` is a single page with no build step: open it in a browser.

* **Panels:** the three panels as in §1.
* **Examples:** K (`□(p → q) → (□p → □q)`), T, D (`◇⊤`), B (`p → □◇p`) and 4, each with its
  system set.
* **Checking:**
  * Each line is checked against the system and the signature. Switching an axiom off marks the
    lines that use its arrows.
  * Arrows are computed as the closure of §2, and each is labelled with how it arises.
* **Rules:** the primitive rules apply.
  * The page computes the new line from the cited lines and the parameters, then shows a preview.
  * Weakening is explicit (§3): start lines take a context, `W` weakens, and rules with several
    premises check that the contexts agree. The examples' lines start in the contexts they need.
    (The first version weakened silently. It was changed at the user's review.)
  * `∨E` and the derived rules are shown but disabled.
* **Rule order:** a toggle switches between citing lines first and picking the rule first, so the
  two orders can be compared (§6).
* **Notation:** a toggle shows `□`/`◇`, or `ν` and `@` throughout.
* **Code:** plain JavaScript in one file. The formula core (parse, expand, open/close, `wf`,
  arrows) is written to be lifted into `core/` (§4).
* **Checked headlessly (Edge):**
  * Every example line is re-derived by the page's own rules (41 of 41).
  * With its axiom off, each example's affected lines are flagged.
  * `W` is checked, the context check of `→E`, and the `νE` targets limited to the tree.
* **Review (user, 2026-12-18):** the design is approved. The user derived
  `□p ∧ □q → □(p ∧ q)` on the page without trouble.
* **Earlier review (user, 2026-12-18):**
  * T's loop was cut off. Fixed: the picture's box is computed from what is drawn.
  * Tree plus a separate arc was more than needed. Now the move is the only arrow (§3,
    Display).
  * Silent weakening joined lines on different trees (B's `→E`). Now explicit (§3).

## 8. Build plan (user, 2026-12-18)

Node.js (LTS, v26) is installed, so the stack is the one in §1: TypeScript, Vite, Vitest. Three
steps, in this order:

1. **The real stage-1 tool.** The mock-up's logic is ported to the structure of §4:
   * `core/` holds the data types, the tree and arrows, and well-formedness. Lean's types are
     declared in full, but the later formers are rejected by the stage check.
   * `rules/` has one module per rule. A rule takes concrete, serialisable parameters, so a saved
     derivation can be rechecked line by line (`check/`).
   * `notation/` holds the parser and printer, and `ui/` the panels.
   * There are tests for parsing, arrows, each rule's side conditions, and the examples.
   * **Done (2026-12-18).** The code is in `web/` (`web/README.md` has the commands).
     * The examples are rule scripts, applied when loaded. There are seven: the mock-up's five,
       plus `□p ∧ □q → □(p ∧ q)` and `◇p → □◇p` in 5.
     * Lines store their parameters, and `check/` re-applies each rule.
     * Switching an axiom off flags the lines that use it. Lines citing a flagged line are
       marked too.
     * 34 tests pass, covering:
       * the notation;
       * trees and arrows for each axiom;
       * well-formedness;
       * each rule's side conditions;
       * every example, also after a JSON round trip;
       * the composer, which builds `□p ∧ □q → □(p ∧ q)` from an empty page.
     * `tsc` is clean.
     * `web/mockup/` is kept for reference; its removal is recorded in `docs/v12-cleanup.md`.
2. **Finish stage 1:**
   * `∨E`;
   * the derived rules, as macros that can be expanded or hidden;
   * the rule explanations, in a side panel or a separate page (§6);
   * save and load as JSON;
   * deleting a line together with the lines that depend on it.
   * **Done (2026-12-18).**
     * **`∨E`** (`or_elim`). Each case's hypotheses must be exactly the `∨` line's plus its
       disjunct at the focus. A case that does not use its disjunct is weakened first (`W`).
       The lines may be cited in any order.
     * **Derived rules** (`rules/derived.ts`): `□I`, `□E`, `◇I`, `◇E`, `¬I`, RAA.
       * Each is a macro built from primitive steps. Every line it adds is checked as a
         primitive line.
       * The last line records the macro (`Line.macro`), and the checker runs it again.
       * A toggle shows a derived rule as one line, or its steps bracketed.
       * `◇I` reads φ at the successor: the node `l` is closed inside φ.
       * Two `◇` eliminations (user, 2026-12-18), both from `◇φ` at `x` and a line on the tree
         with a new leaf `c` above `x`, `φ` assumed at `c`:
         * `◇E` is monotone: `ψ` at `c` gives `◇ψ` at `x`, with `ψ` read at the successor.
           Its expansion needs no RAA. This is the `◇E` of Pfenning and Davies, and Garson's
           `◇Out`.
         * `◇E*` is general: `χ`, not at `c` and not mentioning it, gives `χ`. This is
           Simpson's labelled `◇E`. The expansion goes through RAA, since `◇` is `¬□¬`;
           `⊥` may be at any node.
         * The first version had only the `⊥` case of `◇E*`.
       * A derived rule carries its own note for the collapsed view (`MacroInfo.note`), not
         the note of its last primitive step.
     * **Explanations:** a side drawer (the “Rules ?” button, and “more” beside each rule) shows
       how to read a line, the formulas, the arrows per axiom, and each rule with its schema
       `(T, H) ⊢ₓ φ ⟹ …`, conditions and Lean constructor (or what it expands to).
     * **Save and load:**
       * “Save file” and “Open file” use JSON (`core/serialize.ts`). A loaded file's shape is
         checked, then every line is rechecked.
       * Work is also kept in the browser (localStorage). Loading an example asks first.
       * URL parameters: `?example=N`, `&steps=1`, `&rules=ID`.
     * **Deleting:** the × on a line deletes it with every line depending on it. For a derived
       rule the whole expansion goes. The page asks first, listing the lines; the rest are
       renumbered and unused nodes dropped (`core/edit.ts`).
     * **Examples:** four more, using derived rules:
       * `□(p → q) → (◇p → ◇q)` (`◇E`);
       * `◇□p → p` in B (`◇E*`);
       * `□¬p → ¬◇p` (`◇E*` into `⊥`);
       * `¬□p → ◇¬p`.
     * 55 tests pass, and `tsc` is clean. Step 2 was committed as `d22b562`; the two `◇` rules
       followed.
3. **Lean export.** A derivation is written as a Lean `Proof` term that `lake` checks. This settles
   how node numbers map to Lean's order (§6).
   * **Done (2026-12-18).** Implemented in `web/src/export/lean.ts`, against the support module
     `QML/QML_v14_Export.lean`.
     * **Positions** (the §6 question). Contexts are assigned from the theorem upwards, as
       Lean's rules dictate:
       * the theorem is at `Ctx.root`;
       * `νI` and `D` put their new branch at the context's next branch number (`Ctx.nu`);
       * `W` keeps the premise's positions, in order.

       So a web node gets its Lean position where it is first needed, and a line cited from
       places with different contexts is written once per context. No renaming of proofs is
       needed, and any order of closing works.
     * **Contexts** are all `Ctx.ofPos ps bd f`: empty layers at listed positions, side
       conditions by `decide`. `ν`'s and `goto`'s bodies are of this form definitionally.
     * **Hypotheses.** Each is one term on every line: its context is the smallest it needs.
       `→I` and `∨E` first re-home it to the discharging context (`Proof.Raw.rehome`, via
       `use`).
     * **Each line is a `def`** stating its context, hypotheses and conclusion. Lean checks that
       the rule gives exactly that, by computing `WFF.move` (`νE`) and `WFF.wk` (hypotheses) on
       the concrete formulas.
     * **Proof terms** for arrows are built from the closure (`Tree.Arrow` constructors).
       Membership and inclusion use explicit chains, or `decide`.
     * **Checked.**
       * All 11 examples are in `QML/QML_v14_WebExamples.lean`, generated by
         `npm run export-examples`. The module is in qbuild's `TOP14`, so CI builds it.
       * `#print axioms` gives `propext` and `Quot.sound` only.
       * A test keeps the file in step with the examples.
       * Two further derivations were checked by hand, outside CI: one built through the
         composer, and one closing nodes out of order with `D`.
     * **On the page:** “Export to Lean” downloads `Derivation.lean`; check it with
       `lake env lean`.
4. **CI for the tool** (2026-12-18). The workflow `.github/workflows/web_ci.yml` runs `npm ci`,
   the type check, the tests and the build. It runs when `web/`, the exported examples file or the
   workflow changes. The tests include the check that `QML_v14_WebExamples.lean` matches the
   exporter, and the Lean workflow builds that file.
