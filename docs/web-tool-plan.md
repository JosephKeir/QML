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
   * Planned in §9.
3. **Modal types:** `ν.B`, `@t A`, `□A`; terms with addresses (`app`, `at`); `∀`/`∃` at those
   types.
4. **Possible objects and the strong laws:**
   * `◇A`, `◇⁰`, `◇_x`;
   * `≡` and Leibniz;
   * the strong rows enabled (`law`), with frozen layers (terms' own `ν`).

Each stage lifts the stage check and adds rule modules. The data types stay as they are.

## 6. Open items

* **Lean export.** Done: §8 step 3. It writes a Lean file whose `Proof` term `lake` checks.
  * 2026-12-25 (`docs/v14-plan.md` §7.2s): `Proof.Raw` is retired, so every line is a
    `Proof.Img σ c [hs] φ rN`, its hypotheses' reading a theorem of its own (`rN : HypsIn [hs] c`,
    one per context and list) passed to each rule as `(hin := rN)`; `reseat`/`rehome` are
    `Proof.Img.reseat`/`rehome`, `≡`'s rules `Proof.eqH_refl` (by `Proof.Img.thm'`),
    `Proof.Img.eqH_symm`, `eqH_trans`, `leibniz`, `law`.  The `Proof.Raw` names below are the
    record of how it was built.
  * 2026-12-25, shorter output: `Ctx.in_of_ofTO`/`inc_of_ofTO` no longer spell out the two
    contexts' lists (Lean reads them off the named contexts, `cN := Ctx.ofTO …`), and the layout
    keeps short arguments on one line after a break; each reading is one line, `by hyps_ofTO`
    (`QML_v14_Export`: `HypsIn.cons` and `Ctx.in_of_ofTO` down the list), and `rehome` uses the
    named readings.  `QML_v14_WebExamples` went from 16,225 to 11,822 lines (`FlatExamples`
    1,327 to 1,308); its compile time is unchanged (2m38s before, 2m35s after, `lake env lean`
    on one machine).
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
* **The logic's name** (user, 2026-12-18). It needs a proper name; "V14" is the Lean
  development's version, not a name. Until it has one, the page says "the logic" (the header and
  the export button were changed).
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
  * Decided: from stage 2 (§9.4).

## 7. Mock-up (2026-12-18)

`web/mockup/index.html` was a single page with no build step (deleted 2026-12-22, user; in git history
before that date).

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
     * `web/mockup/` was kept for reference until 2026-12-22 (deleted, user).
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

## 9. Stage 2: first order at base type (draft, 2026-12-18)

*(Draft; the user's decisions of 2026-12-18 are in §9.7.)*

### 9.1 What Lean fixes

* **Terms at `base`** are variables and function symbols applied to terms (`Term.var`,
  `Term.func` through `Func.eval`). A constant is a nullary function symbol.
  * A constant is a term at every node. Function symbols are interpreted world by world
    (`Model.funcInterp`), so `c` at the focus is *`c` evaluated at the focus's world*.
  * **The distinction to draw** (user, 2026-12-18) is between that and the *necessary object*
    `c_□`, rather than "constants are not rigid".
    * `c_□` is Lean's `Term.boxtm`: `nutm (atm ▢0 c)`, of type `□base` (`ν.@▢0 base`).
    * It gives an object per world: `c`'s value at each successor.
  * Stage 2 has only the first. `c_□` comes with the modal types (stage 3), as a term-line
    derivation.
* **A variable is local to its node.**
  * `View.Ty` asks that a variable live at the focus. So a term at node `f` uses only the
    variables declared at `f`.
  * Hence `∀x □P(x)` is not a formula at this stage: inside `□` the focus is the new node, where
    `x` is not visible. Speaking of an object at another world needs the modal types of stage 3,
    and so do the Barcan forms.
  * These are formulas: `□∀x P(x)`; `∀x (P(x) ∧ □q)`; `@1 P(y)` with `y` declared at node 1.
* **Domains may be empty** (`QML_v14_ConsFO`: first-order logic with empty domains). No rule
  gives an object for free, so `∀x P(x) → ∃x P(x)` needs a term, e.g. a constant.
* **Free variables are entries.** Each is declared at a node of the context (`Layer.entries`).
  Lean names them by position, `⟨p, .free n⟩`, the `n`th entry at `p`.
  * A context includes another when each node's entries extend the other's *at the end*
    (`Layer.Le`: a prefix).
* **Bound variables are slots,** `⟨p, .bnd d⟩`, at the focus where the quantifier stands. `d` is
  the tree's next slot number (`Ctx.sd`).
* **The rules.**
  * `all_intro`: the premise is in `Γ.addEntry`, a new entry at the focus, with the same
    hypotheses. Since those lie in `Γ`, none mentions the new entry.
  * `all_elim t` and `ex_intro t`: `t` is a term at the focus.
  * `ex_elim`: the second premise is in `Γ.addEntry`, with `φ` of the new entry as a hypothesis
    there. Its conclusion `χ` is weakened from `Γ`, so `χ` does not mention the new entry.
  * `eq_intro t`: `t = t`, with `t` any term at the focus.
  * `eq_elim s t`: from `s = t` and `φ[s]`, `φ[t]`. Here `φ` is abstracted over a slot at the
    focus.
    * So only occurrences read at the focus are rewritten, not those inside an `@t` to another
      node.
    * `c = d` equates `c` and `d` evaluated at the focus's world. Equality at the other worlds
      is a claim about the necessary objects `c_□` and `d_□` (stages 3–4).

### 9.2 Variables in the tool

* **A variable registry,** like the node registry.
  * A free variable gets a name, a node and its type (`base`) when first made, and keeps them.
  * The same name is the same variable throughout the derivation. A name may be reused in
    separate parts of the derivation, at its own node.
  * Variable names are kept apart from the signature's symbols.
* **A line's context gives each node a set of variables.** The row for a node reads
  `x, y ; P(x), q`: variables, then hypotheses (the layout of `docs/tree-nd-layout.tex`).
  * The hypotheses and the conclusion mention only variables in the context, each at its own
    node, as the focus moves through `@`.
  * Sets, not lists (user, 2026-12-18): the export orders them (§9.6).
* **Colour** (user, 2026-12-18). Free variables have a colour of their own, distinct from
  formulas, in the rows and inside formulas. Bound variables have a second colour (§9.3).
* **Where variables come from:**
  * start lines and `W` add variables at nodes, as they add nodes and hypotheses;
  * `∀I` and `∃E` make the eigenvariable.

### 9.3 Notation and the signature panel

* **The signature panel** enables function and relation symbols of any arity.
* **Input:**
  * `P(x, f(y))` and `s = t`;
  * `∀x φ` and `∃x φ`, typed `all x. φ` and `ex x. φ`, with buttons;
  * `x` is a variable when it is declared (in the context, or by a quantifier around it), and
    a constant when it is a nullary function symbol.
* **Bound variables** (user, 2026-12-18): shown as someone would expect, `x₁`, `x₂`, …, in a
  colour of their own. No `#1`-style indices on the page.
  * Inside the tool they are locally nameless (de Bruijn indices), as nodes are, so formulas
    compare up to renaming of bound variables.
  * On the page, a quantifier binds `xₖ` with `k` its nesting depth in the formula: the
    outermost binds `x₁`, one inside it `x₂`, and side-by-side quantifiers reuse the numbers.
    * This is Lean's naming: a slot's name is the tree's next slot number (`Ctx.sd`), and a
      line's context has no slots, so `xₖ` is slot `k − 1`.
    * After `∀E` the inner quantifiers renumber (`x₂` becomes `x₁`), following the formula.
  * Input: any binder name may be typed (`all y. P(y)`); it is printed back as `xₖ`. Typed in
    ASCII as `x_1`.
  * Free variables are named by the user, but not in the form `xₖ`, which is kept for bound
    ones.

### 9.4 Term lines

*(User, 2026-12-18: in stage 2 already, to test the design; terms may compose function
symbols.)*

* **A term line** is `⊢ t : base` at a focus, in a *view*: a tree and its variables, with no
  hypotheses. A Lean `Term σ V A` depends on the view `V` only.
  * It is listed with the formula lines and numbered like them, with a mark of its own.
* **The rules,** Lean's `Term` constructors at `base`:
  * `var`: a variable declared at the focus gives `⊢ x : base`. It is a start line, in a view
    of the user's choice, as for the other start lines.
  * `fn f`: from term lines `t₁ … tₙ` in the same view, `⊢ f(t₁, …, tₙ) : base` (`Term.func`
    through `Func.eval`).
    * For a constant, `n = 0`, so it is a start line too.
  * `W` weakens a term line, as it does a formula line: more nodes and variables.
* **Use.** `∀E`, `∃I` and `=I` cite a term line whose view is the formula line's (tree,
  variables, focus), or take the term typed (below).
  * When a formula line is picked, the composer offers the term lines that fit it, as chips in
    the free-variable colour.
* **Export.** Each term line is a `def` of type `Term σ V .base`, and the rules cite it.
* **Stage 3** adds the other constructors: pairs, `nutm`, `atm`, `diatm`. Then `c_□` is the
  derivation `c` at the new node, `atm`, `nutm`.
* **Typed terms too** (user, 2026-12-18, option A of the second review). `∀E`, `∃I` and `=I` take
  either a cited term line or the term typed, checked at the line's focus. In Lean the rules take
  any `Term σ Γ.toView T`; a term line is a named one (a `def` in the export, as a typed term is).
  * **Checking typed terms at stage 3** (the user's concern: parts of a term formed at other
    nodes, pairs and `()`). Lean's `Term` is syntax-directed: introduction forms only (η-long,
    β-normal), one constructor per type former, each fixing its type from its parts and the
    *view* its parts are formed in. `pair`/`unit` keep the view; `atm t u` forms `u` at `t` (one
    arrow from the focus, the focus moved); `nutm u` and `diatm x u` form `u` at a new frozen
    branch (with `x`'s content opened, for `diatm`). Eliminations are address steps
    (`fst`, `snd`, `app w`, `at w`, `dia w`), and a variable is an address of base type. So the
    check is one recursion carrying the view, as the formula check already carries one through
    `ν` and `@`. Formulas contain the same terms (`P(⟨s, t⟩)`, `= ` at any type, quantifiers over
    `@t A`), so the formula check needs it anyway: one term checker serves both.
  * **What is hard is the notation**, not the check: writing `atm`, `nutm`, `diatm` and address
    steps in text, and showing which view each part is formed in. That is where term lines earn
    their place: one line per constructor, each in its own view, drawn on its tree. Typed terms
    stay the short form for what is easy to write.
  * **For stage 3 to settle:** term lines' views then need what formula lines' contexts do not
    have yet: frozen branches (`nutm`, `diatm`) and opened contents (`diatm`).

### 9.5 The rules on the page

* **`∀I`.**
  * Cites a line with variable `y` at the focus, where no hypothesis mentions `y`.
  * The conclusion is the premise's context without `y`, and `∀x φ` with `y` abstracted.
* **`∀E`.** Cites `∀x φ` and a term line `t` at its focus. Gives `φ[t]`.
* **`∃I`.**
  * Cites `φ[t]` and a term line `t`, and asks for the target `∃x φ`, since which occurrences
    of `t` to abstract is the user's choice.
  * The tool checks that `φ[t]` is the premise.
* **`∃E`.**
  * Cites `∃x φ` in context `Γ`, and a line `χ` in `Γ` plus `y` at the focus, with `φ[y]`
    assumed at the focus.
  * `χ` must not mention `y`. The conclusion is `χ` in `Γ`, with `φ[y]` discharged.
* **`=I`.** Cites a term line `t`. Gives `t = t` in the term line's view, with no
  hypotheses; `W` adds more.
* **`=E`.**
  * Cites `s = t` and `ψ`, and asks for the target.
  * The tool checks that the target is `ψ` with some occurrences of `s` at the focus replaced by
    `t`, and finds the `φ` for export.
* **Derived rules, later:** symmetry and transitivity of `=`, and the quantifier dualities
  (`¬∀ ↔ ∃¬` and so on).

### 9.6 Lean export

* **`Ctx.ofPos` gains entries:** a count of `base` entries per position. Inclusion stays
  decidable: entries form a prefix.
* **Entry numbers** are assigned from the theorem upwards, as positions are (§8 step 3).
  * The eigenvariable of `∀I` or `∃E` is the next entry at the focus.
  * For `W`, the premise's entries in Lean are the shortest prefix of the conclusion's that holds
    the premise's variables. Extra entries are harmless.
  * So the tool can treat a node's variables as a set, and `W` can add them in any order.
* **Slots:** the export computes Lean's slot numbers (`Ctx.sd`) from the tool's indices.
* **Risk, to test first.** Lean must compute `WFF.inst` and `WFF.instFresh` on concrete formulas
  by unfolding, as it computes `WFF.move` and `WFF.wk` now.
  * A spike comes before the rules: hand-written `∀I`, `∀E`, `∃E` and `=E` proofs, checked with
    `lake env lean`.
  * If unfolding is blocked, the fallback is cast lemmas in `QML_v14_Export`.
* **Spike: done (2026-12-18).** Unfolding works.
  * `QML_v14_Export` now has `Ctx.ofEnt ps bd f`, with `n` base entries at each `(p, n)`, and
    the inclusion lemmas `Ctx.inc_of_ofEnt` and `Ctx.in_of_ofEnt`. The conditions are checked by
    `rfl`, and the proofs are free of `Classical.choice`.
  * Hand-written proofs checked by `lake env lean`, each with axioms `propext` and `Quot.sound`
    only:
    * `∀E` at `c` and at `f(c)`;
    * `∀I` (`∀x (P(x) → P(x))`);
    * `∃x P(x) → ∃x (P(x) ∨ Q(x))` (`∃I`, `∃E`);
    * `=E` on one of two occurrences (`c = d`, `S(c, c)` give `S(c, d)`), and `=I` at `f(c)`;
    * `∀x∀y S(x, y) → ∀x∀y S(y, x)`, where slots renumber after `∀E`;
    * `□∀x P(x) → □P(c)` in K, a slot at a node other than the root;
    * `@1 P(y)` from `P(y)` with `y` at node 1.
  * **Each term must be a `def` of its own.** Written inside a rule's arguments, its symbol is
    still a metavariable when Lean unfolds the instance, and the check fails. Term lines (§9.4)
    export as `def`s anyway.
  * Contexts that `Ctx.addEntry` makes are of the `Ctx.ofEnt` form definitionally, as `ν`'s are
    of the `Ctx.ofPos` form.
  * The spike file was not kept in the repo: the exported examples (§9.8 step 5) will cover the
    same ground.

### 9.7 Decisions (user, 2026-12-18)

* Term lines in stage 2 already, to test the design (§9.4).
* Sets of variables per node, not ordered lists (§9.2).
* Free variables coloured in the rows and inside formulas; bound variables `x₁, x₂, …` in a
  second colour (§9.2, §9.3).
* Constants: the distinction is between `c` at a world and the necessary object `c_□` (§9.1).
* The logic needs a proper name, not "V14" (§6).

### 9.8 Examples, and the order of work

* **Examples:**
  * `∀x(P(x) → Q(x)) → (∀x P(x) → ∀x Q(x))`;
  * `∃x∀y R(x,y) → ∀y∃x R(x,y)`;
  * `∀x P(x) → P(c)`, and `∀x P(x) → ∃x P(x)` with a constant;
  * `∀x∀y (x = y → y = x)`;
  * in K, `□∀x(P(x) → Q(x)) → (□∀x P(x) → □∀x Q(x))`;
  * `□∀x P(x) → □P(c)`.
* **Order of work:**
  1. The Lean spike (§9.6): `inst` and `instFresh` unfold, and `Ctx.ofPos` with entries.
     **Done** (§9.6).
  2. `core/`: terms, the variable registry, well-formedness, substitution and abstraction. Also
     `notation/`, with the `xₖ` printing.
     **Done (2026-12-18).**
     * **Variables** (`core/syntax.ts`). A free variable is its name; the derivation's registry
       (`core/vars.ts`, `Derivation.variables`) gives its node and type. A bound one is an index
       counting quantifiers, apart from the `ν` indices. `instVar` opens a quantifier at a term
       (Lean `WFF.inst`), `absVar` closes a variable, `freeVars` lists them.
     * **Two kinds of line** (`core/line.ts`): formula lines, and term lines `⊢ t : A` with no
       hypotheses. Every context has a set of variables, and `sameCtx` compares them too.
       * A rule says how many term lines it cites (`Rule.terms`); they come after its formula
         lines.
       * `rules/index.ts` `applyRule` checks the kinds before the rule runs.
     * **Well-formedness** (`core/wf.ts`).
       * A free variable must be in the context and read at its own node.
       * A bound variable must be read at its quantifier's node, so `∀x □P(x)` is refused.
       * Symbols are checked with their arities. Terms on their own: `wfTerm`.
     * **The rules carry variables.**
       * Start lines and `W` declare them, and `W` keeps them.
       * `νI` and `D` refuse a leaf with a variable on it: Lean's premise has an empty layer
         there.
       * `Wt` weakens a term line (Lean `Term.wkTo`).
       * The derived rules' start steps pass the variables on.
     * **Notation.**
       * Input: `P(x, f(y))`, `s = t`, `all x φ`, `ex x φ`, `∀`, `∃`.
       * A quantifier binds tightly, like `¬`; with a dot (`∀x. φ`) its scope runs as far right as
         it can.
       * A name in a term is a bound variable if a quantifier around it binds it; otherwise a
         constant if the signature has it, nullary; otherwise a free variable. `parseAt` takes
         the signature.
       * Printing: `∀x₁ (P(x₁) → Q(x₁))` and `¬(s = t)`. In HTML, free variables have class `fv`
         (green) and bound ones `bv` (magenta, `#c2187a`). The user chose magenta on 2026-12-18:
         the first purple was too close to black.
     * **Names.** Symbols may now start with a capital (`P`). `T`, `F`, `all`, `ex`, `nu…` and the
       `x₁` forms are reserved. A variable name is lower case, and belongs to one node.
     * **Files** are version 2; version-1 files load, upgraded with no variables.
     * **Not yet:**
       * The page still says stage 1, and its palette has none of the new rules (steps 3, 4 and
         6).
       * The export refuses variables and term lines until step 5.
       * The rows already show each node's variables in green.
     * 76 tests pass (17 new in `test/stage2core.test.ts`), and `tsc` is clean. The stage-1
       examples and their Lean export are unchanged.
  3. `rules/`: the term-line rules (`var`, `fn`, `W`), then `∀I`, `∀E`, `∃I`, `∃E`, `=I`,
     `=E`, with tests.
     **Done (2026-12-18).**
     * **Term lines** (`rules/terms.ts`).
       * `var`: a variable declared at the focus, started in a view of your choice.
       * `fn f`: from one term line per argument, all in one view and at one focus. A constant
         (`n = 0`) starts in any view. Functions compose.
       * `Wt` (step 2) weakens a term line.
     * **Quantifiers and `=`** (`rules/quantifiers.ts`). Each matches its Lean constructor:
       * `∀I`: the eigenvariable is declared at the focus, no hypothesis mentions it, and it leaves
         the context.
       * `∀E` and `∃I` cite a term line in the formula line's view (tree, variables, focus).
         `∃I` takes the target `∃x₁ φ`.
       * `∃E`: the second line's variables are the `∃` line's plus `y` at the focus. Its
         hypotheses are exactly the `∃` line's plus `φ[y]` there, and `χ` does not mention
         `y`. The lines may be cited in either order.
       * `=I`: a term line gives `t = t`, with no hypotheses; `W` adds them.
       * `=E` takes the target. The tool finds the `φ` with `φ[s]` the line and `φ[t]` the target
         (`abstractPair`), and checks that its slot is read at the focus. So an occurrence
         inside `@` to another node is not rewritten.
     * The explanations cover all eight rules, and the schemas' legend explains `T + y` and term
       lines.
     * **Tests:** 13 new in `test/stage2rules.test.ts`, 89 in all.
       * Theorems: `∀x(P(x) → Q(x)) → (∀x P(x) → ∀x Q(x))`, `∃x∀y S(x, y) → ∀y∃x S(x, y)`,
         `∀x∀y (x = y → y = x)`, and `□∀x P(x) → □P(c)` with derived `□E` and `□I`.
       * The side conditions are tested, and so are saving and loading.
     * **Not yet:** the composer offers none of the new rules (step 4), and the examples wait for
       the export (step 5): the export test checks every example.
  4. `ui/`: the signature panel, colours, term lines, and the term chips.
     **Done (2026-12-18).**
     * **Signature panel:**
       * function and relation symbols of any arity (0 to 9);
       * a *Variables* row of green chips, each with its node. A variable can be removed while no
         line uses it.
     * **Declaring variables.** Start lines and `W` have an *add variables* field: `x, y@1`. A new
       name is declared at the focus, or at the node after `@` (replaced by the context builder,
       step 8). The var rule declares its variable
       too. Deleting the lines at a node drops the variables declared there.
     * **Composer:**
       * The palette has *Quantifiers* (`∀I` … `=E`) and *Terms* (`var`, `fn`).
       * Lines may be cited in any order: formula lines go first, then term lines.
       * `W` on a term line runs `Wt`.
       * `fn` offers the symbols whose arity is the number of term lines cited.
       * `∀I` offers the variables it can generalise.
       * `∃I` and `=E` ask for the target.
     * **Term chips.** When `∀E`, `∃I` or `=I` lacks its term line, the term lines that fit are
       offered as chips; a click cites one. With none, the page says to make one with `var` or
       `fn`.
     * **Page:**
       * Term lines are tinted green.
       * The header says stage 2.
       * The typing help covers `P(x, f(c))`, `s = t`, `all x φ`, `all x. φ` and `x, y@1`.
     * **Tests:** 5 new in `test/stage2ui.test.ts`, 94 in all.
       * The `∀` theorem is built from an empty page.
       * Also tested: variable declarations and bad names, constants and functions, `Wt`, `∃E`
         and `=I` through the composer, and pruning on delete.
     * **Checked** in a headless browser: the panel, the lines and the drawer.
     * **Not yet:** the export (step 5), the examples and the rest of step 6.
  5. `export/`: entries and slots, with the examples exported and checked by `lake`.
     **Done (2026-12-18).**
     * **Contexts.** A derivation with variables uses `Ctx.ofEnt` everywhere: base entries per
       position, and inclusion by `Ctx.inc_of_ofEnt`/`in_of_ofEnt`. One without keeps
       `Ctx.ofPos`, so stage-1 output is unchanged, byte for byte.
     * **Entries** are assigned from the theorem upwards, like positions.
       * `∀I` and `∃E` give their variable the next entry at the focus (Lean's `Ctx.addEntry`).
       * `W`'s premise keeps the shortest prefix of each position's entries holding its variables.
         It may keep an entry it does not name; export check 0 covers that.
       * A hypothesis's context takes the entries up to the variables it mentions.
     * **Bound variables** are slots `⟨p, .bnd d⟩`: `p` is the quantifier's position, `d` its
       depth (Lean's `Ctx.sd`, since a line's context has no slots).
     * **Terms.**
       * A term line is a `def … : Term σ c.toView .base` (`var`; `fn` through `Func.eval`).
       * `Wt` is the premise written at the larger context. Term lines have no hypotheses, so
         this needs no Lean lemma; export check 1 covers it.
       * `=E`'s `s` and `t` are `def`s too, and its `φ` is a `def` over `c.bind .base .base`.
     * **Rules:** `.all_intro`, `.all_elim t`, `.ex_intro t`, `.eq_intro t`, and
       `.eq_elim (φ := …) s t`. `.ex_elim` gets its eigenvariable's hypothesis re-homed
       (`Proof.Raw.rehome`), as `→I` does.
     * **Signature:** `inductive Sym` (relations) and `Fun` (functions), with their arities.
     * **Checked.**
       * All 18 examples and 2 export checks are in `QML_v14_WebExamples` and build with no
         messages (qbuild).
       * The seven first-order theorems have axioms `propext` and `Quot.sound` only.
       * A derivation built through the composer was also checked by hand with `lake env lean`.
  6. The rule explanations, the examples, and the stage check lifted to stage 2.
     **Examples done (2026-12-18).** Seven first-order examples (`FO_SIG`: `c`, `f`, `P`, `Q`, `S`):
     * `∀x(P(x) → Q(x)) → (∀x P(x) → ∀x Q(x))`;
     * `∃x∀y S(x, y) → ∀y∃x S(x, y)`;
     * `∀x P(x) → P(c)`, and `∀x P(x) → ∃x P(x)` given the constant;
     * `∀x∀y (x = y → y = x)`;
     * in K, `□∀x(P(x) → Q(x)) → (□∀x P(x) → □∀x Q(x))`;
     * `□∀x P(x) → □P(c)`.

     The explanations and the stage check were done with steps 2 and 3. 101 tests pass.
  7. **First review (user, 2026-12-18).** Two fixes:
     * **A variable could not move.** A name once used at a node stayed registered there after the
       lines using it were deleted, so `x@1` was refused. Now the registry keeps only variables some
       line uses (`pruneVars` on delete). The composer treats a registered name no line uses as
       free, so it can be declared at any node.
     * **`=I` as a start line.** Lean's `eq_intro` takes a term in any context, so `=I` now also
       starts a line: a context of your choice, hypotheses included, and the term typed. Typed
       terms are checked as `hyp`'s formulas are. The form citing a term line stays. The export
       writes the typed term as a `def` (export check 2, `∀u (f(u) = f(u))`).
     * 103 tests pass.
  8. **Second review (user, 2026-12-18).**
     * **Open lines export.** Any formula line now exports, not only theorems. Its own context is
       built as `νI` would open it: the root at `[]`, each further node a new branch of its
       parent's position, each variable the next entry at its node. The line's internal
       hypotheses (each at its smallest context) are re-seated one by one at their places of the
       tree, `Γ.atPos p`, by `Proof.Raw.reseat` (new in `QML_v14_Export`; `rehome` is now its case
       at the focus), so the file ends in `result : Proof σ c [a0, …] φ`, the `aᵢ` being
       `HypAt`s. Export checks 3 and 4 cover hypotheses at two nodes with a variable, and a focus
       off the root.
     * **Fresh derivation.** The example menu's first entry is *(fresh derivation)*: choosing it
       clears everything (lines, variables, added symbols, system), after a confirmation.
     * **The context builder.** Start lines and `W` build the context in steps, replacing the
       *in the context of / add node / add variables / more hypotheses* fields (and the `x, y@1`
       and `1: []~p` syntaxes):
       1. start from the root alone or from a line's context (with a note on why: lines meet in
          a rule only with the same context);
       2. add nodes one at a time: a new child of a node already there, or a node other lines use
          once its parent is there; the last added can be removed;
       3. the focus, among the context's nodes;
       4. a node, chosen in a menu or by clicking the picture, and its variables and hypotheses.

       The composer keeps the choices as `ctx`, `nodes` (`n3`: a new child of 3; `o4`: node 4 as
       other lines have it), `focus`, `at`, `vars@n` and `hyps@n` (`ctxModel` in
       `ui/composer.ts`).
     * **Terms: either way** (the user's option A). `∀E` and `∃I` take a typed term, checked at
       the line's focus, when no term line is cited; the term lines that fit are still offered as
       chips. Export check 5 (`∀v (∀u P(u) → ∃u P(u))` at `f(y)`) covers it. Stage-3 note in §9.4.
     * **The start formula after the context** (user, trying the page): `hyp`'s formula (and `LEM`'s
       φ, `=I`'s term) now comes below the context box, labelled with the focus it is read at;
       left empty, the message says where to type it and that the nodes' hypotheses are further
       ones. 106 tests pass.

## 10. Stage 3: modal types (draft, 2026-12-18)

Stage 3 lets objects cross worlds. A base variable belongs to its node (§9.1), so stage 2 has no
`∀x □P(x)`. Stage 3 adds the types that carry objects across: `ν.B` (a family over successors),
`@t A` (an object at `t`), and `□A := ν. @▢0 A` (a *necessary object*: a value at every
successor), with products and `𝟙`. `◇A`, `◇⁰`, `◇_x`, `≡` at other types and the strong laws stay
in stage 4.

### 10.1 What Lean fixes

* **Types** (`Ty`): `base`, `unit`, `prod A B`, `nu B` (`B` under one bound world `▢0`),
  `at w A`, `dia A` (stage 4). Well formed at a node (`Tree.WfTy`):
  * `@t A` needs an arrow from the node to `t`, and `A` well formed at `t`;
  * `ν.B` needs `B` well formed at a new branch of the node (any fresh one; the node stays).
* **Variables of any type.** A layer's entries are types, so a variable `y : □base` is declared at
  a node like a base one. `∀x:T` and `∃x:T` range over `T` at the focus, `T` well formed there.
* **Addresses** (`Addr`): a root and steps, typed by `Tree.Ref`.
  * `fst`, `snd`: a product's components.
  * `app w`: a `ν`-family at the successor `w`. It needs an arrow from where the family is held
    to `w`; the type is `B` opened at `w`; the address **stays** where the family is held.
  * `at w`: an object of `@w A`, read at `w`; the address **moves** to `w`.
  * So `y : □base` at node 0 has the value `y.app 1 .at 1 : base` at node 1 (with an arrow
    `0 → 1`), and that address lives at 1.
* **Only base terms meet atoms and `=`** (`Rel`, `WFF.eq`). Objects of other types are used
  through their addresses. `≡` at other types is defined by type (stage 4).
* **Terms** are η-long and β-normal: introductions only (§9.4's stage-3 note), and `Term.eta`
  makes any address a term. So a variable of any type is a term.
  * `unit`, `pair s t`; `atm t u` (`u` formed at `t`); `nutm u` (`u` formed at a new *frozen*
    branch of the focus, closed over it). `c_□ := nutm (atm ▢0 c)`, written `□c`.
* **Instantiation reads terms through their introductions** (`WFF.inst` via `SubE.projTm`): with
  `y := □c`, the address `y.app 1 .at 1` becomes `c` read at 1. The tool's substitution must do
  the same, exactly: Lean checks the export by computing it.
* **Frozen branches.** A term's own `ν` opens a frozen layer: moved into, not out of to older ones.
  It matters only under B and 5 (their return arrows need a thawed node).

### 10.2 Types and variables on the page

* **Typing types:** `base` (shown `ι`), `1`, `A * B`, `nu. B`, `@1 A`, `@#0 A`,
  `[]A`. `[]A` is read at the focus as `□` is in formulas.
* **Quantifiers** take a type: `all y:[]base φ`. Untyped `all x φ` stays `base`.
* **Declaring variables** in the context builder: `x, y:[]base` (a name alone is `base`). The
  registry already stores each variable's type.
* **Bound variables** stay `x₁, x₂, …`; the quantifier shows the type, `∀x₁:□ι`.
* **Rows** show a typed variable as `y:□ι`.

### 10.3 Addresses: notation

Proposal (decision 10.7.2):
* **Raw steps**, postfix: `y.1`, `y.2`, `y[w]` (`app w`), `y@w` (`at w`), `w` a node or `#i`.
* **The `□` abbreviation**: `y_w := y[w]@w`, the necessary object's value at `w`. It is printed when
  abbreviations are on, as `□` is for `ν @▢0`. It is the write-up's route notation (§6 there):
  `y_{1}`, `y_{▢0}`, `y_{1,▢0}` for `□□` objects.
* An address may appear only where it lives (at the focus), as variables do now. The check
  follows `Tree.Ref`: the arrows needed by `app`, the type at each step.

### 10.4 Terms and term lines

* **Typed terms:** `()`, `<s, t>`, `@1 u`, `nu. u`, and `[]u := nu. @#0 u`. Addresses of any type
  are terms. One recursion checks a term and the view each part is formed in (§9.4): `@t` moves the
  focus to `t`; `nu.` adds a frozen leaf at the focus.
* **Term lines**, one rule per constructor, as Lean's `Term`:
  * `var` (now any address visible at the focus, its type read off by `Tree.Ref`);
  * `fn`, `W` as now;
  * `()`, and `pair` from two term lines in the same view;
  * `at` (Lean `atm`): from a term line at `t`, the same line with focus `s` and type `@t A`,
    if `s → t`;
  * `nu` (Lean `nutm`): from a term line at a frozen leaf `c` of the focus, `ν.B` with `c`
    closed;
  * a start rule for a frozen leaf: term lines' views gain frozen nodes (drawn hollow?).
* Typed terms and term lines are interchangeable wherever a rule takes a term (§9.8 item 8).

### 10.5 The rules

* **`∀I`, `∀E`, `∃I`, `∃E` at any type** (`T` well formed at the focus). `∀I`'s eigenvariable
  carries its type; `∀E` and `∃I` take a term of the slot's type; `∃E`'s new variable gets it.
* **`νI`, `νE`, `@I`, `@E`, `D`, `W`** move or rename nodes inside types and addresses too, not
  only in formulas (`WFF.move`).
* **`=I`, `=E`** stay at base.
* **The stage check** admits `ν`, `@`, products and `𝟙` in types and terms; `◇A` waits.

### 10.6 Lean export: a spike first

Four things to settle in Lean before the code, as stage 2's spike did:
1. **Typed entries:** `Ctx.ofEnt` with a list of types per position (now a count of `base`s).
2. **`WfTy` proofs** for the types the tool writes. `Tree.WfTy.nu` quantifies over every fresh
   branch, so `decide` cannot do it: a Boolean checker with a soundness lemma
   (`Ty.wfB`, choice-free) in `QML_v14_Export`, or proofs built by the exporter.
3. **`Ref` proofs** for addresses with steps (`⟨B, ref, arrow, rfl⟩`), and `Term.eta` for
   variables of non-base type.
4. **Instantiation by computation:** that `WFF.inst` with `nutm`/`atm` terms unfolds on concrete
   formulas, as `WFF.inst` at base does (terms as `def`s).

**Spike done (2026-12-18).** Lemmas in `QML_v14_Export` (stage 3 section), choice-free, built
with `--strict`; the hand-written checks below build with axioms `propext` and `Quot.sound` only
(kept out of the repo, as stage 2's were).
1. **Typed entries:** `Ctx.ofTy ps bd f` with `ps : List (Pos × List Ty)`. The entries' types are
   proved well formed on the positions alone (`Tree.ofPos`, whose goodness is free): proving them
   in the context's own tree would need its goodness, which is being built. Inclusion:
   `Ctx.inc_of_ofTy`/`in_of_ofTy`, checked by `rfl` (`Tree.tyLe`, a prefix test by `decEq`).
   `ofTy` generalises `ofEnt`; whether stage-2 output moves to it is for step 5 (§10.8).
2. **`WfTy` proofs:** `Tree.WfTy.nu_of_bd` proves `ν.B` from its body at the next branch `bd`
   alone, plus the body's support in the tree (else the body might name `bd`'s own position).
   The exporter then writes every proof with concrete positions: `.nu_of_bd good ⟨_, rfl⟩ supp
   (fun _ => .at arrow .base)`, arrows from its generator.
3. **Addresses:** `⟨rfl, ⟨_, rfl, arrow, rfl⟩⟩` types `y.app w .at w` (the `app` step's
   `∃ B, Ref … ∧ ArrowW … ∧ T = B.inst …`); bound slots as `.root ⟨p, .bnd d⟩`.
4. **Instantiation computes:** `∀E` at `□c` gives `□P(c)`, at `⟨c, c⟩` through `.1` gives
   `P(c)`, at a variable `z : □ι` written η-long (`nutm (atm 0 (z.app 0 .at 0))`) gives
   `□P(z_▢0)`. The whole converse Barcan derivation (`hyp`, `νE`, `@E`, `∀E` at `y_1`, `@I`,
   `νI`, `∀I` at `□ι`, `→I`) checks line by line.
* **Elaboration notes for the exporter:** a `nutm` term's body is a `def` of its own at
  `c.toView.child` (else the view is unknown when its proofs are read); `goto_elim` names its
  `Γ`; inclusions name `Δ` and `Γ` (as now). Variables of non-base type are written η-long by the
  exporter, so `Term.eta` is not needed.
* **Not yet tried:** `@t A` types away from the root, `∃E` at a typed slot, frozen branches under
  B and 5. To be covered by export checks in step 5.

### 10.7 Questions

1. **Scope.** Products and `𝟙` in stage 3 with `ν.B` and `@t A`; `◇A` and `≡` in stage 4. Agreed?
2. **Address notation** (10.3): raw `y[w]`, `y@w`, `y.1`, `y.2`, and `y_w` for `□`'s value.
3. **Type notation:** `ι` for `base` (decided below); `ν.B`, `□A`, `@t A`, `A × B`, `𝟙`.
4. **Term lines' new rules** (10.4), and frozen leaves in the picture.

**Decided (user, 2026-12-18):**
1. Scope agreed: products and `𝟙` in stage 3 with `ν.B` and `@t A`; `◇A`, `≡` and the strong laws
   in stage 4.
2. The abbreviation `y_w` for `y[w]@w`, with a way to see the full address: the *abbreviations*
   switch expands it everywhere (as it does `□` to `ν @▢0`), and hovering over an abbreviated
   address shows it in full.
3. The base type is shown `ι` (Church's type of individuals) and typed `base`. `D`, used in the
   user's notes, was set aside: it clashes with the axiom D.

### 10.8 Examples, and the order of work

* **Examples:**
  * converse Barcan for necessary objects (K): `□∀x P(x) → ∀y:□ι □P(y_{▢0})` (Lean:
    `QML_v14_Barcan`, `cbfBox`);
  * `∀y:□ι □P(y_{▢0}) → □P(c)`: `∀E` at `□c`;
  * in T, `∀y:□ι (□P(y_{▢0}) → P(y_{0}))`;
  * products: `∀p:ι×ι P(p.1) → ∀x P(x)`, `∀E` at `<x, x>` (the pair read through its first
    component).
* **Order:** (1) the Lean spike (10.6); (2) core: types, addresses, terms, substitution through
  introductions, the stage check; (3) rules, with `WFF.move` on types and addresses; (4) UI:
  typed quantifiers and variables, term lines' new rules, frozen leaves; (5) export; (6) examples
  and explanations.

* **Step 2, the core: done (2026-12-18, uncommitted).**
  * `syntax.ts`: the stage is 3 (`◇A`, its terms and steps, `◇⁰` refused). World references are
    mapped into types (`mapTyRefs`), addresses and terms (`mapTermRefs`), so `openAt`, `closeAt`
    and `freeNodes` reach them; a bound world index counts every world binder around it (a
    formula's `ν`, a type's `ν`, a term's own `ν`). `openTy`/`closeTy`, `openTerm`/`closeTerm`.
  * **Substitution through introductions:** `instVar` reads each occurrence's steps through the
    term put for the variable (`project`, Lean's `SubE.projTm`): `.1`/`.2` into pairs, `[w]`
    into `ν. u` (its branch sent to `w`), `@w` into `@w u`; a variable takes the steps on.
  * `wf.ts`: one checker carrying the view (nodes, parents, frozen nodes): types (`Tree.WfTy`, a
    `ν` body at a frozen new branch, the node staying), addresses (`Tree.Ref`, `Addr.pos`),
    terms by their introductions (a `ν. u` body at a frozen new branch of the focus, its type
    closed over it), atoms and `=` at `ι`, quantifiers at any well-formed type, a context's
    variables' types at their nodes. `termType`, `wfType`.
  * `tree.ts`: `arrows` takes frozen nodes (no B converse or 5 step out of one, as Lean's
    `Free`).
  * Notation: typed quantifiers `all y:[]base φ` (`∀x₁:□ι`), types `base` `1` `A * B` `[]A`
    `@1 A` `nu. A`, addresses `y[1]` `y@1` `y.1` `y.2` `y_1` `y_{1,#0}`, terms `()` `<s, t>`
    `@1 u` `nu. u` `[]u`; printed with `ι`, `𝟙`, `×`, `□`, routes `y_{1,▢0}` (raw with
    abbreviations off). `parseTy`; `base` reserved as a name.
  * The exporter refuses addresses with steps and typed quantifiers until step 5.
  * Tests: 9 new (`test/stage3core.test.ts`), 115 in all.
  * **Left for step 3:** frozen nodes in a line's view (the `nu` term rule's leaves), and the
    rules moving nodes inside types and addresses (they use `mapRefs`, which now reaches them).
* **Step 3, the rules: done (2026-12-18, uncommitted).**
  * **Frozen nodes** in a term line's view (`View.frozen`; `sameView` compares them). Formula lines
    never have any (Lean's contexts are thawed), so a term line with a frozen node cannot meet one.
    `checkCtx` checks them in the tree, no variable at one, and every variable's type well formed
    at its node.
  * **Quantifiers at any type:** `∀I` takes its variable's type; `∀E` and `∃I` check the term's
    type against the slot's (typed or from a term line); `∃E`'s eigenvariable must have the `∃`'s
    type; `=I`/`=E` stay at `ι`.
  * **Term lines:** `var` takes any address living at the focus (`addr`, η as Lean's
    `Term.eta`); `fn` as before, its arguments of type `ι`; new `()` (`unit`), `pair`, `at`
    (`atT`, Lean `atm`: a term at `t` seen from `s` with `s → t`, type `@t A`) and `nu` (`nuT`,
    Lean `nutm`: a frozen leaf of the focus closed, type `ν.B`). `Wt` may add frozen nodes and
    thaw frozen ones, never freeze a thawed one (Lean `Layer.Le`). So `□c` is built as `c` at a
    frozen leaf, `at`, `nu`.
  * **Leaves:** `νI` and `D` refuse a leaf that a variable's type mentions.
  * The explanations cover the new rules and the types.
  * Tests: 8 new (`test/stage3rules.test.ts`), 123 in all: converse Barcan for necessary objects
    through the rules, `∀E` at `□c` typed and as term lines, T's `□P(y_▢0) → P(y_0)`, products,
    `∃` at `□ι`, and the side conditions (a frozen node starts no B arrow).
  * **For step 4 (the page):** the composer's fields for the new rules (`at`'s source, `nu`'s
    leaf, `()`'s view), frozen nodes in the context builder (for term lines), typed variables
    (`y:[]base`), and the palette's term chips by type.
* **Step 4, the page: done (2026-12-18, uncommitted).**
  * **Context builder:** variables typed at a node, `x, y: []base` (a name alone is ι; a name
    already used keeps its type, a different one is refused). For term lines *add* also offers
    *a new frozen child* (`f3` in `ch.nodes`), drawn dashed; `W` on a term line keeps its frozen
    nodes and can add more.
  * **`var`** takes `y`, `y: []base` (declared at the focus with the type) or an address `y_1`,
    `p.2` (its root must be declared; it joins the view).
  * **New rules on the palette** (Terms): `()`, `pair`, `atm` (its source: nodes with an arrow to
    the focus) and `nutm` (its leaf: frozen leaves of the focus). The term rules are named as
    Lean's constructors: "at 2" read like a node. The palette explains what each lacks (no
    frozen leaf: weaken with one).
  * `∀E`'s term chips are filtered by the `∀`'s type.
  * **Display:** term lines show their type (`□c : □ι`); rows and the variable chips show a
    variable's type unless ι; the header says stage 3; the typing help covers types, addresses
    and terms; the drawer explains types and necessary objects.
  * Tests: 5 new (`test/stage3ui.test.ts`), 128 in all; converse Barcan from an empty page and
    `□c` as term lines checked in a headless browser too.
  * **`x` is kept for bound variables** (user, trying the page, 2026-12-18): with a variable
    `x : □ι`, its value at node 1, `x_1`, printed with a subscript, read as the bound `x₁`. So `x`
    can no longer be declared (as a variable or a symbol); derivations saved with one still load.
    129 tests.
* **Step 5, the export: done (2026-12-18, uncommitted).**
  * Lean: `View.wfTy_base/unit/prod/at/nu` in `QML_v14_Export` (a quantifier's `hT` inside a
    formula, where the context has no name: the view comes from the expected type).
  * `web/src/export/lean.ts`: contexts carry typed entries; `Ctx.ofTy` (with the entries' proofs,
    each a `show View.WfTy (Ctx.ofPos …).toView T from …`) when a variable has a type other than ι,
    `Ctx.ofEnt`/`Ctx.ofPos` otherwise, so stage-2 output is unchanged byte for byte. Quantifiers
    with their types and `hT`; addresses with `Tree.Ref` proofs step by step; terms by their
    introductions, `Term.nutm (V := …)`; a variable of another type written η-long; a stage-3 term
    line written from its term. A hypothesis's smallest context also takes its variables' nodes
    and the nodes their entries' types mention. Frozen positions start no B or 5 arrow.
  * Export checks 6–12 (`QML_v14_WebExamples`): converse Barcan for necessary objects; `∀E` at `□c`
    built as term lines; T's `∀y:□ι (□P(y_▢0) → P(y_0))`; `∀E` at a variable of type `□ι`
    (η-long); a pair through `.1`; `∃I` at `□c`; an open line with `y : □ι`. All build with no
    messages (qbuild `--strict`: no sorry, no choice); the six theorems have axioms `propext` and
    `Quot.sound` only.
  * Not covered by a check yet: `@t A` away from the root, B or 5 with a frozen branch, `∃E` at a
    typed slot (each is in the generator; step 6's examples can add them).
* **Step 6, examples: done (2026-12-18, uncommitted). Stage 3 is complete.** Six worked examples
  (`Ex18`–`Ex23` in `QML_v14_WebExamples`, each a theorem with axioms `propext` and `Quot.sound`):
  * K: `□∀x P(x) → ∀y:□ι □P(y_▢0)`, converse Barcan for necessary objects (`y_1` as a term line);
  * `∀y:□ι □P(y_▢0) → □P(c)`, `∀E` at `□c` built as term lines (`c` at a frozen leaf, `atm`, `nutm`);
  * T: `∀y:□ι (□P(y_▢0) → P(y_0))`;
  * products: `∀u:(ι × ι) S(u.1, u.2) → ∀x S(x, x)`, `∀E` at `⟨y, y⟩`;
  * B: `∀x P(x) → □∀a:(@0 ι) @0 P(a@0)`, objects of the root seen from a successor (an `@t A`
    type away from the root, B's converse arrow);
  * `∃y:□ι □P(y_▢0) → □∃x P(x)`, `∃E` at a necessary object.

  A quantifier's type is printed in parentheses when it would run into the formula
  (`∀x₁:(@0 ι) @0 P(…)`, `∀x₁:(ι × ι)`), as typed. The explanations were done with steps 3 and 4.
  135 tests. Still without an example: B or 5 with a frozen branch (the generator handles it).

## 11. Stage 4: possible objects, `≡` and the strong laws (draft, 2026-12-19)

Stage 4 is the rest of §5: possible objects (`◇A`, `◇⁰`, `◇_x`), `≡` at every type, and the strong
laws (the system panel's greyed-out rows). It is larger than stage 3, so the proposal is to split
it (decision 11.7.1):
* **4a, possible objects:** `◇A`, its terms (`diatm`) and contents (`o.dia t`), `◇⁰` with its rules,
  and `◇_x`/`□_x` as notation with derived rules.
* **4b, `≡` and the strong laws:** `≡` by type with its laws, and the rows of the system panel as
  axioms (Lean's one rule `law`).

### 11.1 What Lean fixes

* **`◇A`, possible objects.** A type former like `ν.B`: `A` is formed at a new branch of the node
  (`Tree.WfTy.dia`). An object `o : ◇A` held at `s` has, at each successor `t` (`s → t`), a
  *possible content* `o.dia t` (`Tree.Wit`). It is **not a value until opened**: `Tree.Ref` types
  `o.dia t` only where it is opened (`Tree.Opened`). No type mentions an object; presence belongs
  to formulas (`docs/v14-presence-proofs.md` §11).
* **`◇⁰_y φ`** (`WFF.opn`), `y = o.dia t`: the content is present where it lives, and `φ` holds with
  it opened. Its context is `Γ.openW y`: the layer at `t` records `y` as opened.
  * `opn_intro` (needs `y` already opened in the premise's context) and `opn_elim` (from `◇⁰_y φ`,
    assume `φ` with `y` opened, conclude `χ` not mentioning it) — the `∃`-like pair.
* **Derived:** `◇_x φ := ◇◇⁰_{x.dia ▢0} φ`, `□_x φ := ¬◇_x¬φ` (`WFF.diaX`, `boxX`).
* **`diatm x u`**: a possible object built on a held one `x` (visible at the focus), from a term `u`
  at a new frozen branch with `x`'s content there opened (`View.diaBody`). It is present where `x`
  is (D18: terms redescribe contents, never make new extents).
* **`≡`** (`WFF.eqH`), by recursion on the type: `=` at ι, `⊤` at `𝟙`, `∧` at `×`, `ν. (≡ of the
  values)` at `ν.B`, `@t (≡)` at `@t A`, and at `◇A`: `□(either present → both present ∧ ≡ of the
  contents)`. Its laws are derived in Lean: `Proof.Raw.eqH_refl`, `eqH_symm`, `eqH_trans`,
  `leibniz` (from `t ≡ s` and `φ[t]`, `φ[s]`).
* **The strong laws** (`LawInst`, one rule `law`; plan §7.2m): rows `onto`/`inj`, halves
  `box`/`dia`, kinds K (`edge`), T (`loop`), B (`conv`), D (`ser`, under `¬ν¬`), 4 (`comp`), 5
  (`eucl`), each gated by its axiom. `onto` rows are axioms (premise `⊤`): e.g. `onto box edge`
  (comprehension) `∀n:B[t]. ∃o:ν.B. o.app t ≡ n`; `onto dia edge` (naming) `∀n:@t A[t]. ∃o:◇A.
  @t ◇⁰_{o.dia t} (o.dia t ≡ n@t)`. `inj` rows have premises (`x.app t ≡ y.app t` gives `x ≡ y`).

### 11.2 The page: possible objects (4a)

* **Types:** `◇A`, typed `<>A`, shown `◇A`.
* **Contents** (decided 11.7.2): `o.dia t` written `o⦃t⦄`, typed `o{t}` (`o⦃▢0⦄` at a bound
  successor).
* **Contexts record what is opened:** a node's row shows its opened contents after its variables,
  e.g. `(y, o⦃1⦄ ; hyps)`, in teal (`#0b7285`) there only, not in formulas; `W` may add openings;
  the context builder has an *opened* field per node.
* **Formulas:** `◇⁰_{o⦃1⦄} φ` (typed `<>0_{o{1}} φ`, or `<>0_o{1} φ`; also `◇0`) and the derived
  `◇_o φ`, `□_o φ` (typed `<>_o φ`, `[]_o φ`), read at the focus as `□`/`◇` are.  A subscript is a
  name with steps up to the next space, or anything in braces (`<>_{p.1} φ`); printed text puts it
  in braces when it has steps.
* **Rules:** `◇⁰I`, `◇⁰E` (Lean `opn_intro`, `opn_elim`); derived `◇_xI`, `◇_xE` in the pattern of
  `◇I`/`◇E` (the K paradigm: the plain rule with the witness carried along).
* **Terms:** `diatm` as a term-line rule (a frozen leaf with `x`'s content opened there, closed), and
  typed `<>_x u`, shown `◇_x u` (`u` at the term's own branch `▢0`, so `◇_o o⦃▢0⦄` is `o`
  η-expanded); addresses through contents once opened.

### 11.3 The page: `≡` and the strong laws (4b)

* **`≡` is notation** (decision 11.7.3): the tool computes `WFF.eqH` and shows `s ≡ t` when a
  formula is exactly `≡`'s unfolding at its type, as it shows `□` for `ν @▢0`. Typed `s == t` (or
  `≡`).
* **Its laws are rules** that export as calls to Lean's derived proofs, not as expansions:
  `≡refl` (`Proof.Raw.eqH_refl`), `≡symm`, `≡trans`, and `≡E` (`Proof.Raw.leibniz`, as `=E` with a
  target). `=I`/`=E` stay for ι.
* **The system panel's strong rows become checkboxes**, gated by their axioms (a row of 4 needs 4
  on). `inj` rows of D and the `ser` rows sit under D.
* **One rule, `law`:** choose a row in force, the arrow (or lift pair) and the type; the line
  concludes the row's instance (an axiom: no premise) or, for an `inj` row, cites its premise.

### 11.4 Core, rules and export

* **Core:** `Ty.dia`, `diatm`, the `dia` step and `opn` in the stage check, wf (`Tree.Wit`,
  `Opened`), printing and parsing; a context's opened contents (`View.opened`); `eqH` as a function
  on terms, reading them through their introductions (η-expanding addresses first, as Lean's
  terms are η-long); the strong rows' formulas (`WFF.ontoBox`, `ontoDia`, `injBox`, …).
* **Rules:** `opn_intro`, `opn_elim`, `diatm`, the `≡` rules, `law`; `νI`/`D` refuse a leaf an
  opened content mentions.
* **Export, a spike first** (as stages 2 and 3):
  1. contexts with openings (`Ctx.ofTy` grows an `opened` list per position);
  2. `diatm` terms and addresses through contents (`View.diaBody`);
  3. **`≡` is defined by well-founded recursion** (`termination_by T.size`), so it may not unfold by
     `rfl`: the exporter may have to bridge with its equation lemmas (`WFF.eqH_nu`, …) or casts,
     unlike everything so far. The main risk; settle it first;
  4. `law` instances: the `ModalSys` instance with `onto`/`inj` flags, `LawInst` constructors,
     and the rows' formulas computed by Lean (`WFF.ontoBox` through `Term.eta`).

**4a spike done (2026-12-19).** In `QML_v14_Export` (stage 4a section), choice-free, `--strict`:
* `Tree.WfTy.dia_of_bd`, `View.wfTy_dia`: `◇A` from its body at the next branch, read there.
* `Ctx.ofTO`: layers with typed entries and opened contents; each opening lives at its layer and is
  a possible content of the tree (`Tree.Wit` needs no goodness, so no circularity). Inclusion
  `Ctx.inc_of_ofTO`/`in_of_ofTO` by `rfl` (`Tree.toLe`, `Addr.memB`).
* Checked by hand, axioms `propext` and `Quot.sound`: `◇⁰E` with `∃I` at the opened content
  (`@1 ◇⁰_{o⦃1⦄} P(o⦃1⦄)` gives `∃x P(x)` at 1); `◇⁰I` (a content opened again); `∀E` at `o`
  written η-long, `diatm o (o⦃▢0⦄)`, computing to `@1 ◇⁰_{o⦃1⦄} ⊤`; inclusion from nothing opened
  into something opened.
* Proof shapes for the exporter: `hy : ∃ X, Wit y X` is `⟨_, _, rfl, arrow, rfl⟩`; a content's
  `Ref` is `⟨_, rfl, arrow, rfl, _, _, rfl, rfl, mem⟩` (`Opened`: position, layer, membership);
  `diatm`'s view is named, `Term.diatm (V := …) x ⟨_, rfl, rfl⟩ hA body`.
* A clean-up entry records the four context constructors (`docs/v12-cleanup.md` §6).

**4b spike done (2026-12-19).** In `QML_v14_Export` (stage 4b section; it now imports
`QML_v14_EqHLaws`), choice-free, `--strict`:
* **The risk was real:** `WFF.eqH` and `Term.eta` (well-founded recursion) do not unfold on concrete
  formulas: `rfl`, `rw`, `unfold` stop at the inner `≡` (its arguments are terms read through their
  introductions, not constructor forms) and `simp` loops.
* **The bridge: copies with fuel.** ⭐`WFF.eqHF n`, ⭐`Term.etaF n` recurse on `n` (structurally),
  falling back on the originals at `0`; ⭐`WFF.eqH_eqHF`, ⭐`Term.eta_etaF` equate them for every
  fuel, and `WFF.eqH_size`, `Term.eta_size` take the type's size, with which they compute all the
  way.  Checked by `rfl` against the exporter's explicit forms at `□ι` and at `◇ι` (`□(either
  present → both present ∧ =)`).  Clean-up entry: the copies (`docs/v12-cleanup.md` §6).
* **How the exporter uses it** (each checked by hand, axioms `propext` and `Quot.sound`):
  * lines keep `≡` written out (it is notation); the `≡` rules cast by a *term*:
    `Proof.Raw.cast (WFF.eqH_size t s) (Proof.Raw.eqH_refl _ t)` out of Lean's form, `(…).symm`
    into it (`eqH_symm`, `eqH_trans`, `leibniz (φ := slot formula) (t := …) (s := …)`);
  * a law's conclusion (`WFF.ontoBox`, `ontoDia`, …, holding `≡` and `Term.eta`) and an `inj`
    row's premise (`≡`'s `ν`-body moved, `WFF.eqHNu …|>.move (Γ.nuE …)`) cast by the *tactic*
    `by simp only [WFF.ontoBox, WFF.eqH_size, Term.eta_size]; rfl`;
  * **the law step goes in a `def` of its own**, cast in the next: a `by decide` inside the law's
    arguments (the exporter's `WfTy` proofs) is run after the cast's tactic, which then fails on the
    unfinished proof (found in the spike: inline arguments fail, named ones pass);
  * checked: comprehension (`onto box edge`), naming (`onto dia edge`), necessity of distinctness
    (`inj box edge`, premise and conclusion cast), `≡refl`, `≡symm`, `≡trans`, Leibniz at `□ι`.
* The law's type (`B`/`A`) is given explicitly (`(B := …)`): it is not inferred from `WfTy` proofs.

### 11.5 Examples (to choose)

* 4a: `◇_o φ`'s rules on a possible object; `o : ◇ι` held at the root, `◇_o P(o⦃▢0⦄) → ◇∃x P(x)`
  (the converse of naming: a content, where present, is an object there; writeup §12).
* 4b: `≡` reflexive at `□ι`; Leibniz at `□ι` (`y ≡ z → □P(y_▢0) → □P(z_▢0)`); with
  `onto box edge` (comprehension), the Barcan form for necessary objects `∀y:□ι □P(y_▢0) →
  □∀x P(x)`; with `onto dia edge` (naming), the possibilist form `◇∃x P(x) → ∃o:◇ι ◇_o P(o⦃▢0⦄)`;
  with `inj box edge`, necessity of distinctness.

### 11.6 Order of work

4a: (1) spike items 1–2; (2) core; (3) rules; (4) page; (5) export; (6) examples. Then 4b: (1)
spike items 3–4; then the same steps.

**4a step 2, core: done (2026-12-19).**
* The stage check is gone: every former of the syntax is supported (`≡` is notation, the strong
  laws rules).
* Views carry `opened` (a set of contents, free roots; `line.ts`: `openedOf`, `contentNode`,
  `extras`), compared by `sameView` and checked on load.
* `wf.ts`: `◇A` at a new branch, the content step (an arrow from the holder, lands at `w`, a value
  only where opened), `◇⁰` (`Wit`, then its body with the content opened), `diatm` (held at the
  focus, body at a frozen branch with the content opened, its type formed without the opening), and
  a context's openings checked as possible contents.  Openings are keyed with a bound root by its
  quantifier's level, so the key survives further quantifiers.  The entry points take a `Place`
  (tree, variables, frozen, opened); the recheck now passes a term line's frozen nodes too.
* Substitution as Lean's `SubE`: a content `p⦃w⦄` with `p := diatm x u` lands on `x⦃w⦄`
  (`wIdx`), a held object on `x` (`held`, `heldOf`); a value read through `p⦃w⦄` is `u` with its
  branch sent to `w` (`project`).
* Notation as §11.2; tests in `test/stage4core.test.ts`.  The export refuses `◇` (types, contents,
  `◇⁰`, `diatm`, opened contents) until step 5.

**4a step 3, rules: done (2026-12-19).**
* Every rule builds its conclusion from `placeOf` (tree, variables, frozen nodes, openings), so
  openings are carried through; start rules (`hyp`, `⊤I`, `LEM`, `=I`, the term starts) take
  `opened`; `W`/`Wt` may add openings, never drop one; `checkCtx` checks them as possible contents.
* `◇⁰I` (`opn_intro`): from `⊢ φ` with `y` opened, `⊢ ◇⁰_y φ`, the opening kept.  `◇⁰E`
  (`opn_elim`): from `⊢ ◇⁰_y φ` and `⊢ χ` with `y` opened and `φ` at the focus, `⊢ χ` if `χ` is
  well formed without the opening.
* `diatm` (term line, `Term.diatm`): from `⊢ u : A` at a frozen leaf `c` of `s` whose only opening
  is `x⦃c⦄` (`x : ◇X` held at `s`), `⊢ ◇_x u : ◇A` at `s`, `c` and the opening closed.
* Leaves: `νI`, `D`, `nutm` refuse a leaf an opening lives at or mentions; `∀I` refuses an
  eigenvariable a content of which is opened; `∃E` and `∨E` compare openings (and `∨E` variables:
  it did not before).
* Derived: `◇_xI` (`◇⁰I`, then `◇I`), `◇_xE` (`◇⁰I` at `c`, assume `◇⁰_{x⦃c⦄} φ` and `◇⁰E`, then
  `◇E`: gives `◇_x ψ`), `◇_xE*` (to `⊥` at `c`, `◇⁰E`, then as `◇E*`).  `◇I`, `◇E`, `◇E*` were
  refactored to work from built lines; their setup now checks openings.
* Tests in `test/stage4rules.test.ts`, among them the converse of naming,
  `∀o:◇ι (◇_o P(o⦃▢0⦄) → ◇∃x P(x))`, by `◇_xE*`.

**4a step 4, page: done (2026-12-19).**
* The context builder has an *opened* field per node: `o` opens `o⦃n⦄` at node `n`, or a content is
  written in full (`q{1}` at 2 is `q⦃1⦄⦃2⦄`); a copied line's openings, and `W`'s premise's, come
  along; every start rule and `W`/`Wt` pass `opened`.
* Rows show a node's openings after its variables, highlighted (`.opn`, an amber background; teal
  `#0b7285` until 2026-12-19, too close to the variables' green), not in formulas.
* *Copy as text* (2026-12-19) copies the derivation as Unicode text, as shown (`lineText`): per line
  its number, rule, cited lines and tree edges, then the rows; the lines shown are numbered 1, 2,
  3, … (the page keeps the real numbers, with gaps where a derived rule's steps are hidden).
  Dragging over a line selects text instead of citing the line.
* Messages (2026-12-19, from trying the page): `◇_` given a content of type ι says it takes the
  possible object itself (`<>_y φ` with `y{#0}` in φ, or `<>0_{y{1}} @1 φ` for node 1); a node's
  content read inside ◇ says the new world is `#0`; “not opened” lists the three ways to open; the
  help text has both forms as an example.
* Palette: `◇⁰I` and `◇ₓI` choose the content among the line's openings (`◇ₓI`'s at the focus) and
  `◇ₓI` its source; `◇⁰E` is offered on lines with different openings; `diatm` needs the focus at a
  frozen leaf with one content opened there.  The derived rules are named `◇ₓI`, `◇ₓE`, `◇ₓE*`.
* Help text, explanations (a paragraph on possible objects, schemas with `T + o⦃t⦄`), header
  “stage 4a: possible objects”.  Checked in headless Edge: the converse of naming as a derivation
  (rows, teal openings, `◇_o`, `◇⁰`), and the builder with an opened field.
* Tests in `test/stage4ui.test.ts`.

**4a step 5, export: done (2026-12-19).**  No new Lean was needed beyond the spike's lemmas.
* With an opened content on some line, every context is `Ctx.ofTO` (positions, typed entries,
  openings); otherwise the export is unchanged (stages 2 and 3 byte for byte).  Inclusions by
  `Ctx.inc_of_ofTO`/`in_of_ofTO` and `rfl`.
  *Since 2026-12-22 (clean-up):* every export uses `Ctx.ofTO`, whatever the stage; `Ctx.ofEnt`
  and `Ctx.ofTy` are gone, and `Ctx.ofPos` remains only as the positions-alone view on which
  entries are checked well formed.  Empty entry or opening lists are discharged at once
  (`noEntries rfl`, `noOpenings rfl`).
* Addresses are resolved to Lean addresses (root entry or slot with its type, steps at positions)
  and proved by one function: a content step is `⟨_, ref, arrow, rfl, _, _, rfl, rfl, mem⟩`, the
  membership found in the view's opening lists; a `Wit` (`◇⁰`'s content, a context's opening) is
  `⟨_, _, ref, arrow, rfl⟩`.
* The opening lists are kept exactly as Lean makes them: `◇⁰I`'s and `◇⁰E`'s premises and a `◇⁰`'s
  body have the content appended (`Γ.openW y`, a repeat if already there), a `diatm` body has its
  own branch's list `[x⦃c⦄]`; `W` filters the lists to its premise's openings.  Lean accepts a
  premise written at `Ctx.ofTO …` where `Γ.openW y` is expected (definitional unfolding).
* A hypothesis's smallest context has the openings its formula needs: the formula is written once
  with nothing opened, and the contents not found are collected.
* `◇A`: `View.wfTy_dia`; an address of `◇A` η-long is `Term.diatm` on itself, its content opened at
  the term's own branch; a `diatm` term likewise, `hA` stated at the view seen from the branch.
* `Ctx.ofTO`'s lists are laid out as breakable terms (lines within 100 characters).
* Export checks 13–17 (`web/src/export/checks.ts`, in `QML_v14_WebExamples`): `◇⁰E` with `∃I` at an
  opened content, `◇⁰I` (an open line with an opening), `∀E` at `o : ◇ι` η-long, `∀E` at a typed
  `diatm` and at one built as term lines, and the converse of naming as a theorem by `◇ₓE*`
  (`∀o:◇ι (◇_o P(o⦃▢0⦄) → ◇∃x P(x))`); each with axioms `propext` and `Quot.sound`.

**4a step 6, examples: done (2026-12-19).  Stage 4a is complete.**  Four worked examples
(`web/src/examples.ts`, Ex24–27 in `QML_v14_WebExamples`, each a theorem with axioms `propext` and
`Quot.sound`):
* K for `◇_o`: `∀o:◇ι (◇_o (P(o⦃▢0⦄) ∧ Q(o⦃▢0⦄)) → ◇_o P(o⦃▢0⦄))`, by `◇ₓE`;
* the converse of naming, `∀o:◇ι (◇_o P(o⦃▢0⦄) → ◇∃x P(x))`, by `◇ₓE*`;
* `□∀x P(x) → ∀o:◇ι □_o P(o⦃▢0⦄)`, by `◇ₓE*` (to `⊥`) and `¬I`;
* `∀o:◇ι (◇_o P(f(o⦃▢0⦄)) → ∃p:◇ι ◇_p P(p⦃▢0⦄))`, `∃I` at `◇_o f(o⦃▢0⦄)` built as term lines
  (`var` at a frozen leaf with the content opened, `fn`, `diatm`).
Next: 4b (`≡` and the strong laws), from its spike (§11.4 items 3–4).

**4b step 2, core: done (2026-12-19).**
* `core/eqh.ts`: ⭐`etaTerm` (Lean `Term.eta`, de Bruijn: under a term's own branch the address is
  shifted and `▢0` is that branch); ⭐`eqH(T, s, t, focus)` (Lean `WFF.eqH`, a variable of a type
  other than ι read through its η-expansion); `showEqH` (display: `readEqH` rebuilds the type and
  terms from the formula's shape, `contract` takes them back to addresses, and the unfolding is
  recomputed to confirm); `termTy`/`addrTy` (types of terms, for the parser).
* **Display rule:** `s ≡ t` only when the formula is exactly `≡`'s unfolding, at a type other than
  ι, of two *addresses* (variables with steps): `□(y_▢0 = z_▢0)` is `y ≡ z`, `u.1 = v.1 ∧ u.2 = v.2`
  is `u ≡ v`, `@1 (a@1 = b@1)` is `a ≡ b`; `a = b ∧ c = d` and `□(c = f(c))` stay as typed (they are
  `≡` of pairs or `□`-terms, but reading them so would mislead).  With abbreviations off, the
  unfolding.
* Parsing: `s == t` (or `≡`), typed by `termTy` from the declared variables and the quantifiers'
  types; `parseAt` takes the variables (`vars`), and the composer passes them (the context
  builder declares every node's variables before parsing its hypotheses).
* `core/laws.ts`: ⭐`lawInstance(law, half, kind, {focus, other, ty, x, y})` → `{pre, post}`, the
  fourteen `LawInst` constructors: K/T/B `ontoBox`, `ontoDia`, `inj` from `≡`'s `ν`-body at `t`
  (`openAt`); D under `¬ν_f¬` (`serD`), its inj rows axioms; 4/5 `inj` from `ν_t` over `≡`'s body,
  onto 4 `ontoLiftB`/`ontoLiftD`, onto 5 `ontoLiftBE`/`ontoLiftDE` (pair `(s, focus)`, arrow
  `focus → s`).  Checked against the spike's exported forms (comprehension, naming, inj box edge)
  and well formed for every row where its pair is.
* Found on the way: the context builder read `y, z: []base` as `y : ι, z : □ι`, against the help
  text; now a type is shared by the untyped names before it (`parseVarDecls`).
* Tests in `test/stage4bcore.test.ts` (14) and `stage4ui.test.ts`; 187 in all.

**4b step 3, rules: done (2026-12-19).** In `rules/eqh.ts`:
* ⭐`≡refl` (`Proof.Raw.eqH_refl`): as `=I`, at any type: a start line with the term typed, or from a
  term line (no hypotheses).  `≡symm`, `≡trans` (either order): a `≡` line is read by its shape
  (`asEqH`: exactly `≡`'s unfolding, at ι `=`), so they work at every type, ι included.
* ⭐`≡E` (`Proof.Raw.leibniz`), as `=E` with a target: `abstractEq` zips the cited line and the
  target, abstracting the places where one reads `s` and the other `t` *through the same steps*
  (`y_▢0` / `z_▢0` for `y ≡ z` at `□ι`; `p⦃▢0⦄` in a `◇⁰` subscript; `u.1` at a product), then
  checks by putting `s` and `t` back; the slot must be well formed as a variable at the focus (Lean:
  `φ` over `Γ.bind T`), so `@1 P(y_1)` is rewritten (y's value reached from the focus) but nothing
  of another node's own variables.  Objects are named by their addresses when they contract to one
  (`named`).
* ⭐`law` (axiom rows: every `onto` row, and D's `inj` rows) as a start line: the row (on in the
  system panel, with its axiom), the pair's other node and the type; the pair as Lean's `ArrowK` /
  `LiftK` (K any arrow `f → t`, T the loop, B both ways, 4 `f → t`, 5 inj `t → f`, 5 onto `f → s`).
  `law (inj)` (`lawInj`, inj rows outside D): cites the premise, the conclusion `x ≡ y` typed (it
  names the objects); the premise must be the row's, else the message prints it.
* Display, as decided in step 2: `@1 (o_1 = n@1)` is `≡` at `@1 ι` of two addresses, so the
  comprehension instance shows as Lean states it, `∀x₁:@1 ι, ∃x₂:□ι, x₂[1] ≡ x₁`, and the premise of
  necessity of distinctness as `y[1] ≡ z[1]`.
* Explanations (schemas, conditions) for the six rules.  The composer has no fields for them yet
  (step 4), and the export refuses them (step 5).
* Tests in `test/stage4brules.test.ts` (14), among them the Barcan form for necessary objects from
  comprehension, `(∀y:□ι □P(y_▢0)) → □∀x P(x)`, through `law`, `∀E`, `∃E`, `=E`, `∀I`, `νI`; 204 in
  all.

**4b step 4, page: done (2026-12-19).**
* System panel: the strong rows are checkboxes (`data-strong`, saved in the file's `system.strong`),
  greyed while their axiom is off; the note says rule `law` uses the rows ticked.
* Composer: `law` has a *row* menu (the rows in force: ticked, axiom on; `rowsOn`), the context
  builder, the pair's other node (only the nodes that make the pair with the focus, `pairNodes`; none
  for T's loop and D) and the objects' type (a new field kind `ty`); `law (inj)` a row menu, the other
  node (from the cited line's tree) and the conclusion `x ≡ y`.  `≡refl` as `=I`; `≡E` a target.
  Palette messages: no row on (tick one in the system panel), `needs ⊢ s ≡ t`.
* Explanations: a paragraph on `≡` and the strong laws; header “stage 4: possible objects, ≡ and the
  strong laws”.
* Checked in headless Edge: a fresh page, comprehension ticked, `law` with node 1, a variable there
  and a hypothesis, giving `∀x₁:@1 ι, ∃x₂:□ι, x₂[1] ≡ x₁`.  Tests in `test/stage4bui.test.ts` (6);
  211 in all.

**4b step 5, export: done (2026-12-19).** In `export/lean.ts`, as the spike found:
* The instance lists the strong rows in force: with any, `scoped instance sys : ModalSys where`,
  one field per line, `onto := fun | .dia, .edge => true | _, _ => false` one row per line (without
  any, the old one-line form, so earlier exports are unchanged).
* `≡refl`: `Proof.Raw.cast (WFF.eqH_size t t) (Proof.Raw.eqH_refl _ t)` (`addHyps` when the line has
  hypotheses); `≡symm`, `≡trans`: each premise cast into Lean's form, `(WFF.eqH_size s t).symm`, the
  result cast out; `≡E`: `Proof.Raw.leibniz (φ := pN) (t := …) (s := …)` with the slot formula `pN`
  a `def` at `c.bind T hT` (the `∀` body `abstractEq` found), the `≡` premise cast in.  The objects
  are `def`s of η-long terms (`named`, then the exporter's `term`).
* `law`: the pair as a `theorem` of its own (`ArrowK`, `LiftK`), the law step a `def` of its own
  (`law1 := (Proof.Raw.law (H := …) (.ontoBox (k := .edge) (B := …) rfl hp1 hT hB) .top_intro :
  Proof.Raw σ c [..] _)`), the line `Proof.Raw.cast (by simp only [WFF.ontoBox, WFF.eqH_size,
  Term.eta_size]; rfl) law1`; D's rows (`.ontoBoxD rfl rfl …`, their types' proofs at `Γ.nu Γ.focus
  Γ.here`), the lifts (`.ontoLiftB`, …, `E` for 5).  `law (inj)`: `.box`/`.dia`/`.liftB`/`.liftD`
  on the conclusion's objects, the premise cast into Lean's form inside the law step (`WFF.eqHNu`,
  `eqHDiaBoth`, `eqHDiaNu`).  Generated files switch off the unused-simp-argument lint (each cast
  names its row's formula and both fuel lemmas; not every lemma fires).
* Found on the way: a composite arrow written `.trans rfl (.up …) …` did not elaborate when its
  middle position was an edge's (Lean cannot guess the branch number); `.trans` and `.eucl` now name
  the middle, `(q := …)`, `(p := …)` (every export with 4 or 5 changes accordingly).
* Checked: fourteen scratch exports, each compiled (axioms `propext`, `Quot.sound`): the `≡` rules
  at `□ι` as a theorem, the Barcan form for necessary objects from comprehension, naming, T, B, D
  (onto box, inj dia), 4 (box along a composite arrow, dia), 5 (box, dia), inj box, inj dia, inj
  box at 4's lift.  Thirteen of them are export checks in `QML_v14_WebExamples` (`checks.ts`);
  tests in `test/export.test.ts`; 214 in all.

**4b step 6, examples: done (2026-12-19).** Five worked examples, Ex28–32 in `QML_v14_WebExamples`,
each a theorem at the root (axioms `propext`, `Quot.sound`):
* Ex28: `∀o:◇ι o ≡ o` by `≡refl` (`≡` at `◇ι` written out: wherever either is present, both are);
* Ex29: Leibniz at `□ι`, `∀y z:□ι (y ≡ z → □P(y_▢0) → □P(z_▢0))`, by `≡E`;
* Ex30: comprehension gives the Barcan form for necessary objects, `(∀y:□ι □P(y_▢0)) → □∀x P(x)`
  (`law`, `∀E` at `@1 n`, `∃E`, `=E`, `∀I` at node 1, `□I`);
* Ex31: necessity of distinctness, `∀y z:□ι (¬y ≡ z → □¬(y_▢0 = z_▢0))`, by `law (inj)` from
  `@1 (y_1 = z_1)`;
* Ex32: naming gives the possibilist form, `◇∃x P(x) → ∃o:◇ι ◇_o P(o⦃▢0⦄)`, by contradiction (in K the
  witness is at the successor and the conclusion at the root, so `⊥`, which is global, carries the
  argument through `∃E` at node 1, naming at `(0, 1)`, `∃E` on `o`, `◇⁰E` on `o⦃1⦄`, `◇E*`, RAA);
  `≡symm` at ι turns `o⦃1⦄ = n` round.
* Found on the way: a goal `all p:<>base p == p` (only bound variables) needed the variable registry;
  `≡` now asks for it only when a side has a free variable.
* Stage 4b is complete.

### 11.7 Decisions (user, 2026-12-19)

1. **Split** into 4a (possible objects) and 4b (`≡`, strong laws): agreed.
2. **Contents are `o⦃t⦄`**, typed `o{t}`. Compared on mock-ups: a superscript `oᵗ` clashes with the
   subscripts already in use (a bound `x₁` with a content, a content inside `◇⁰`'s subscript);
   `o↑t` reads worse than brackets; `⟪t⟫` is too close to the pairs `⟨s, t⟩`; `⟦t⟧` was set aside
   so that users stay free to write semantic brackets; `⌈t⌉` suggests rounding.
3. **`≡` as notation**, its laws as rules exported to Lean's derived proofs: agreed.
4. **Opened contents** are shown in the node's row, in their own colour (teal `#0b7285`), in the
   declarations only, not in formulas.
5. **Quantifiers with a comma** (2026-12-19): typed `all x : base, P(x)` or `ex x : base. P(x)` (the
   scope runs as far right as it can; without punctuation a quantifier still binds tightly), and
   shown `∀x₁:A, φ`: bracketed only when something follows (`(∀x₁, P(x₁)) → Q`, `Q → ∀x₁, P(x₁)`);
   a type is bracketed only if it is a product; in a context row, a hypothesis whose scope runs to
   its end is bracketed when another follows (`printOpen`, `printList`).  What is printed reads back
   as the same formula (tested).

## 12. Sharing the tool (2026-12-19)

The page is static: all checking runs in the browser, so it needs no server of its own.
* **One file** (`npm run build:single` → `web/dist/proof-tool.html`): the script and styles written
  into the page, so it opens from disk and can be sent to people directly.  The ordinary build
  (`dist/index.html` + `assets/`) needs to be served: browsers refuse its module script from a
  `file://` address (checked in Edge: blank page; the one-file page runs).
* **GitHub Pages** (`.github/workflows/web_pages.yml`, run by hand only): builds, tests and
  publishes `web/dist`; live at https://josephkeir.github.io/QML/ (2026-12-19; `main` fast-forwarded to `wip/v14`, re-run the workflow from `main` to update).  Needs the workflow on the default branch (to run it by hand), Pages'
  source set to GitHub Actions, and the branch allowed in the `github-pages` environment.  The
  repository is public but `wip/v14` has not been pushed (2026-12-19), so this route publishes
  the development too: the user's decision.

## 13. A flat K mode (wanted, user 2026-12-21; under way 2026-12-22)

The write-up introduces modal types through **plain weak K** before the full system (which is
then motivated as the way to deal with the rest of the cube), so the tool should offer that
system on its own: a plain context (one list, no nodes or tree displayed), `□` and `◇_x`
primitive, V12's types (base, unit, pairs, `□A`, `◇A`), weak K only.  It needs the whole flat
proof system first (Lean side: flat ND rules for `FForm`, sound by the translation of
`QML_v14_ConsFlat`, or each rule derived in the logic so the export goes through the existing
`QML_v14_Export`); earlier iterations (V12's K-only calculus) are the model.  Timing: next
week's usage at the earliest (user, 2026-12-21).

### 13.1 Decisions (user, 2026-12-22)

* **Lean target: V12's calculus** (`QML/QML_v12_Proof.lean`, namespace `V12`): exactly this
  language, sound and complete for K (`V12.soundness`, `QML_v12_Completeness`).  V12 stays frozen:
  the export support is a new file importing it.  Its models are V12's, so the flat mode links to
  the logic through the write-up (and `QML_v14_ConsFlat`'s `FForm`, the same language read in the
  logic's models), not through a Lean bridge.
* **A switch in the system panel**: "flat K" beside the flags; picking it hides the tree, nodes,
  `goto` and `@`, and swaps in the flat language and rules; the examples list gets a flat section.

### 13.2 What V12 fixes

* **Types** `VarType`: `ι` (`Var`), `1`, `A × B`, `□A`, `◇A`.
* **Variables** are paths (`VarSymb`): a root (free `u`, or a quantifier's slot), then steps
  `fst`/`snd` (components) and `box`/`dia` (a necessary object's content inside `□`, a possible
  object's content inside `◇_x`).  A context is a map from paths to types; `□`'s view sees only
  the necessary objects' contents (`Ctx.boxIn`), `◇_x`'s also `x`'s content (`Ctx.diaIn x`).
* **Terms** (annotated by their witnesses, `Ann`): base paths, functions, `()`, pairs, `□t`
  (`boxtm`, `t` built inside `□`), `◇_x t` (`diatm`, `t` built inside `◇_x`).
* **Formulas**: atoms, base `=`, `⊤`, `⊥`, `∧`, `∨`, `→` (`¬φ := φ → ⊥`), `∀`/`∃` over a type,
  `□φ`, `◇_x φ`; `□_x φ := ¬◇_x¬φ`; equality at other types defined (`eqRec`).
* **Rules** (`V12.Proof`): hypotheses a list (weakening, contraction, exchange explicit: the
  export uses `Proof.ofSubset`/`lookup`); `∧`, `∨`, `→` intro/elim, `⊤I`, `⊥E`, `lem`; `∀I`/`∃E`
  with a fresh free variable (`bindFree`), `∀E`/`∃I` at a term of any annotation
  (`instantiate`); `=I`, `=E` at base type; pair elimination; **`K□`**: from `Δ ⊢ φ` in `□`'s
  view, `□Δ ⊢ □φ`; **`K◇`**: from `ψ, Δ₂, Δ₁ ⊢ φ` in `◇_x`'s view, `◇_x ψ, □_x Δ₂, □Δ₁ ⊢ ◇_x φ`;
  `◇⊥`: from `◇_x ⊥`, `⊥`.  Weak K only: no naming, no other axioms.
* **Spike (2026-12-22, scratch):** hand-written proofs check by unfolding, as V14's export does:
  `□(Q ∧ Q) → □Q` (`K□`), `∀x (P x → P x)` (`∀I`: `bindFree` unfolds), `∀x P x ⊢ P y` (`∀E`:
  `instantiate` unfolds), `◇_x P(x◇) → ◇_x (P(x◇) ∨ Q)` (`K◇`).  Contexts must be `abbrev`s
  (or reducible) so `Ctx.NoSlots` is found.
* **Spike, the rest (2026-12-22, scratch `flatspike2.lean`):** all check, by unfolding: `∃E`
  (`∃x P x ⊢ ∃x (P x ∨ Q)`), `=E`, pair elimination, `K◇` with a `□_x` and a `□` hypothesis,
  `∀E` at `□t` and `◇_x t`, `∀I` over `□ι` with a hypothesis weakened in, and the converse Barcan
  formula `□∀y P y ⊢ ∀y:□ι □P(y□)`.  Hypotheses are reindexed by explicit membership proofs
  (`HypsIn`: `.head`/`.tail`, then `Proof.ofSubset`), so no `decide` on formulas.  Pair
  elimination needs its side conditions as closed terms (named theorems): with tactic blocks
  they are still metavariables when `bindPair` has to unfold.  The formulas the rules produce
  (`φ` at `∀I`, `∃E`, pairs) are given explicitly.

### 13.3 Order of work

1. **Spike, the rest**: `∃E`, pair elimination, `=E`, `K◇` with `□_x` and `□` hypotheses, `□t`
   and `◇_x t` terms, `Proof.ofSubset` by `decide`; the export-support file (contexts from a list
   of declarations, the side conditions by `decide`/`fresh`).
2. **Core** (`web/src/flat/`): types, paths, views, terms, formulas, well-formedness, lines (a
   list of typed variables and hypotheses, a conclusion), serialisation; tests.
3. **Rules**: V12's, with weakening automatic; the derived ones the earlier stages offer where
   V12 derives them (`raa` from `lem`, `□_x` as a defined operator); tests.
4. **Page**: the system-panel switch; notation (parse and print) for paths and the flat formers;
   the composer and the explanations in flat mode.
5. **Export** to V12; export checks built in CI.
6. **Examples**: a flat section (K for `□`, `K◇`, the converse Barcan formula, quantifiers over
   necessary and possible objects).

### 13.3a Status (2026-12-22)

Steps 1, 2, 3, 5 and 6 done, committed 143f3e3; step 4 (the page) done, uncommitted.
* The page: a `Flat K` switch in the system panel (the tree derivation is kept); `web/src/ui/flat.ts`
  (lines with their scope, `in □ · ◇_u`; the composer: context from a line or typed, the rule's
  fields, a preview; `eqE` takes the target and computes the motive, `subst.motiveOf`),
  `flatExplain.ts` (the drawer's entries, `flat-{id}`), `flat/edit.ts` (delete with dependants,
  the save format `qml-flat-derivation`).  A `show content marks` toggle; URL `?flat=N&marks=0`.
  Saved in the browser beside the tree derivation; files of either kind open.
* `web/src/flat/`: `syntax.ts`, `ctx.ts` (contexts as entry lists; maps, `boxIn`, `diaIn`,
  `rootFresh`), `wf.ts`, `subst.ts` (`instantiate`, `abstract`, `bindPair`), `print.ts` and
  `parse.ts` (marks optional; contexts as text, `u:[]base, [], v:base, <>_u`), `line.ts`,
  `rules.ts` (V12's constructors; results projected to the judgement), `check.ts` (RAA, the
  checker), `export.ts`, `examples.ts` (nine examples).  `web/src/export/layout.ts`: the layout
  printer, moved out of `lean.ts` unchanged (`QML_v14_WebExamples.lean` is byte-identical).
* Lean: `QML/QML_v14_FlatExport.lean` (`HypsIn`, `re`), `QML/QML_v14_FlatExamples.lean`
  (generated, `npm run export-examples`; in `TOP14`; the web tests check it is current).  Every
  example builds; `theorem_` uses `propext` and `Quot.sound` only.
* Export lessons: symbols pinned (`.R (σ := σ)`), so a formula elaborates before Lean knows `σ`;
  arguments the expected type fixes left `_`; named formula, term and list arguments ascribed
  with their context; each line recomputed by its rule before export (hypothesis order is Lean's).

### 13.4 Settled (user, 2026-12-22)

* **Notation for contents**: V12 writes `v.box` and `x.dia`; the page writes them with
  subscripts, `c□` and `o◇` (a necessary object's content inside `□`, a possible object's inside
  `◇_o`), the box or diamond set as a subscript.
* **The marks can be turned off** (user, 2026-12-22): in flat K they are redundant, read off the
  modal operators enclosing the term.  Inside `□` the view holds only contents (`Ctx.boxIn` keeps
  only paths ending in `box`), inside `◇_x` also `x`'s, so a name written under a stack of scopes
  denotes its content through them, and the type fixes where each step goes: walking the path
  outwards in, a `□` scope (or `□t`) adds `box` where the type reached is `□A` (projections act
  only at products), a `◇_x` scope (or `◇_x t`) adds `dia` exactly where the path is `x` and
  `box` otherwise.  So: a display option (marks shown by default), and the parser accepts both
  forms (marks inferred where left out, checked where given).
* **Classical rule**: both `lem` and reductio; reductio exported through `lem` and `∨E`.

## 14. Frozen branches removed (2026-12-25; `docs/v14-plan.md` §7.2r)

The logic no longer freezes a term's own branch, so the tool drops frozen nodes everywhere.
* *Core*: `View` has no `frozen` set; `tree.ts`'s `arrows` and `arrowWhy` take no frozen nodes, so
  under B and 5 a term's own branch has its converse and Euclidean arrows; `wf.ts` forms bodies at
  any new branch; `serialize.ts` drops a legacy `frozen` key when loading.
* *Rules and page*: `nu`/`dia` term rules need no frozen leaf (a leaf child of the focus will do);
  the composer's new-frozen-child option and the hollow (dashed) frozen nodes are gone.
* *Export*: `View.wfTy_nu`/`wfTy_dia` take the body's proof directly; the examples are
  regenerated.  New test: under B a term's own branch has the converse arrow (`□@0 c`, the
  constant family, typechecks).
* The earlier sections' mentions of frozen leaves describe the tool before this change.
