# Write-up notes

Framings and arguments agreed with the user for the eventual write-up.  Each entry names its source
(spec section, design note); the detailed arguments stay there.

## 1. The organising principle: axioms are arrow operations, their content is transport

*(Agreed 2026-12-07; spec §5.20, "The object maps at one world" and its refinements.)*

A modal system is a set of **operations on arrows**; its content about objects is the **transport of
domains along those operations**; its strong forms say that each transport is **onto**.  Nothing
else is added per axiom: formula formers (`□`, `◇_x`, `◇⁰`, `⇑`, binders) are the same in every
system (2026-11-17 end state).

| Axiom | Arrow operation | `□` half (at a child) | `◇` half | Propositional, at a child | Strong form |
|---|---|---|---|---|---|
| K | — | `box : ⇑□A → A` | `dia : ⇑◇A → ?A` | `⇑□p → p` | — |
| T | loop | `here : □A → A` | `here : ◇A → ?A` | `□p → p` | `here` onto |
| B | converse | `back : □A → ⇑A` | `back : ◇A → ⇑?A` | `□p → ⇑p` | `back` onto |
| 4 | composition | `keep : ⇑□A → □A` | `keep : ⇑◇A → ◇A` | `⇑□p → □p` | `keep` onto |
| 5 | Euclidean side step | `side : □A → ⇑□A` | `side : ◇A → ⇑◇A` | `□p → ⇑□p` | `side` onto |
| D | an arrow out of each world | none | none | `□p → ◇p` | existence (`DStrongW`) |

* Read at a child `c` of `p`, with `⇑A` as a type (objects of `A` at `p`) and `?A` the possible
  contents (present or absent; `◇⁰` alone turns `?A` into `A` where present).
* Both halves map the same way.  The `◇` law's propositional form runs outward (`p → ◇p` for T):
  types are not formulas, since a value does not determine a possible object.
* *Patterns.*  T is K with the `⇑` dropped (the predecessor is the world itself); B is K with the `⇑`
  moved to the other side (the converse); 5 is to 4 as B is to K.  B and 5 are the two axioms whose
  maps land in a `⇑` type, which is why `⇑` is ineliminable exactly with them.
* *D is the principled exception.*  Its arrow operation makes an arrow from nothing, relating no two
  arrows, so it transports no objects: no map, and its strong form is existence, not surjectivity.
  Read at a child, D's law would be "a map `A → ?A`": a child presupposes an arrow, which is all D
  says, so any such law holds in K.  The map itself is not wanted in K either: with `?A` as bare
  "possibly present" it only adds redundant expressions (a `?A` term is usable only under `◇⁰`); with
  `?A` as a held possible object's content it builds the full extent (D18) and turns weak D into
  `DStrongW`.  Likewise `□A → ◇A` is not D's map.
* *Base, not axioms.*  Presence (`◇⁰`, `?A`) belongs to K's language; axioms add maps on what the base
  supplies.
* *History worth telling.*  v12 repeatedly added per-axiom structure (`Back`, `Ret`, links,
  `ret_monoS`, side terms with laws) and each time folded it back into a map plus a law.  The table is
  where that ends.
* *Status.*  T, 4 (and their strong forms) are built this way (`Tree.Arrow`, `box_elim` with an
  arrow, one `Cover` row per strong form).  B's and 5's maps need `⇑A` as a type to be stated at one
  world (end-state decision, cleanup entry "`∀ⁱ`/`∃ⁱ` binders are a stand-in").  Strong 5's onto form
  (D12) is unbuilt; it is stated as extension rows today.

## 2. Why `⇑` is in the language

*(2026-12-07; spec §5.20, "Why `⇑` at all"; `v12-modal-extensions.md` §12.41 continued, §12.46.)*

* `⇑` has no frame condition (sound in K), so it is no axiom's operator: it is how one world refers to
  its predecessor, and B, 4, 5 use it (table above).
* *Needed for B, as `◇⁰` is for T.*  T's open instance `P ⊢ ◇P` needs a possible object whose value is
  here (`◇⁰`).  B's open instance `□∀m:□A.(□P(m.box) → ⇑P(m.back))` needs a way to say "here" from
  the child: `m` is bound at the child, the consequent is about the parent, and from the child `□`/`◇`
  reach the parent only generically.  Propositionally `□(□p → ⇑p) ↔ (◇□p → p)`; the open object blocks
  the elimination.
* *Craig:* weak B (and weak KB5, KDB5, S5) lacks Craig without `⇑` (separating example, paper).
  Strong forms dissolve it.  *Completeness* does not need `⇑`.
* Eliminable without B (K, D, T, 4; K45, KD45).

## 3. B's domains, three cases

*(2026-11-10; memory note `project_qml_b_domains_split.md`.)*  Weak B: frame only; strong B: necessary
objects cover (`□`-BF); `BStrongW`: possible objects cover (`◇`-BF).
