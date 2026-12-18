---
name: qml-metatheory-todo
description: "Metatheorems to prove after completeness work — strong completeness/compactness, generalisation on constants, uniform substitution, cut elimination, Craig interpolation"
metadata: 
  node_type: memory
  type: project
  originSessionId: 82584446-806a-4407-a2ac-aca5e14b84dd
  modified: 2026-09-17T12:52:51.616Z
---

Theorems the user wants proved eventually, **after the entire modal cube is finished** (user,
2026-10-03: "most of the metatheory stuff can probably wait until the entire cube is finished"; strong
completeness and compactness are already done per system).  Order: docs/v12-roadmap.md. Full notes are in the repo at `docs/v12-metatheory-todo.md`; read that
before starting any of them.

1. **Strong completeness and compactness** — nearly free: `Theory.Derives` is already finitary and
   `World.ofHenkin` takes arbitrary sets.
2. **Generalisation on constants** (V14 DONE 2026-12-18, QML_v14_GenConst: base constants at the root focus, T and B off, scope forced; done for DECLARED VARIABLES 2026-11-06, `Proof.genVar`; for constants = nullary function symbols OPEN: generalising promoted `□ᵏ f` to `x : □ᵏ Var` FAILS with T, 4, strong B (counterexamples in the repo doc, item 2), should hold in K/D/weak B; user has a proof-theoretic proof in mind for K; later find a way to state 'depends only on the end points') — replace a declared constant by a same-typed eigenvariable and
   bind it; the declaration cannot be dropped (no non-empty domains).
3. **Uniform substitution** — the substituted formula may use only the atom's own indices.
4. **Cut elimination** (added 2026-09-18) — user already has the sequent calculus in mind; ND is close
   to a sequent system. May hold only for K; S5 classically needs hypersequents or similar.
5. **Craig interpolation** (added 2026-09-18) — holds for propositional K/T/S4/S5 but fails for many
   *quantified* modal logics (Fine 1979, first-order S5 with constant domains). Would be a notable
   result here because the system makes possible objects expressible. Likely needs item 4.
7. **Proof-theoretic versions of the semantic corollaries** (added 2026-11-06): Leibniz at every
   type and uniform substitution, done semantically for the cube in `QML_v12m_SemAdmissible`
   (`leibnizCube`, `usubstCube`, built 2026-11-07); the
   proof-theoretic versions (every flag, K5/KD5 included) go in `QML_v12m_ProofAdmissible`.
   Generalisation on declared variables is already proof-theoretic there (`Proof.genVar`).
4b. **Cut elimination for K, KD, K4, KD4: DONE 2026-11-07 (GK extended with copies cp4/kp4 and serial; GKShift; ModalSys.GKSys replaced IsK; subformula property and Craig for all four; sharp subformula for all four via WFF.SubC (subformulas up to copies); S5 prospects recorded (docs item 4); Fine's counterexample has an interpolant in our S5 (QML_v12m_FineExample); S5 pinned, KT and S4 next; KT needs a Here paper check)** (GK, GKSubst, GKCut: GK.cut; GKEq: IsK, ident, replace; GKFromND: Der.ofProof; GKToND: toND, provable_iff_der = ND provable iff cut-free GK derivable, presented ctx, K; CRAIG INTERPOLATION FOR K DONE (GKInterp: Occ, Itp, Itp.swap, GK.interp, GK.craig; relation symbols only); SUBFORMULA PROPERTY DONE incl. both sharpenings (GKSubform: GSub with refl_eq/repl atoms, GKS, GK.subformula; GKSubSharp: SubF, SharpSub, GSub.sharp, GK.subformula_sharp_of_provable); next interpolation) (docs item 4): GK = G3c (Kleene style, principal formulas retained, membership contexts), equality Ref/Repl on ATOMS (user agreed), the user's symmetric K rules (◇ and □_x are notation), pair_elim/weak_ctx not primitive; all reductions checked on paper, none fails; 4 500-7 000 lines; next: build. User's aim: subformula property, then interpolation; K only.
6. **`T_dia∀` ⇔ positive-Φ rule** (added 2026-09-18; SET ASIDE by the user 2026-11-07: `T_dia∀` is no longer the rule, the `Here`-atom `T_dia` with `here_intro`/`here_elim` is natural itself, so the motivation is gone) — Lean keeps `T_dia∀`; the paper states "from
   `Φ⟨x:=t⟩` and `c:◇A; Φ(c) ⊢ φ` infer `φ`", `Φ` positive in `x`. Prove the equivalence in Lean
   once strong-T completeness is done.

**V13 list (user, 2026-12-06)**, recorded in `docs/v12-metatheory-todo.md` §9: subformula property, uniform
substitution, generalisation on constants, canonicity of the models, conservative extension results (over
the propositional and the non-modal fragments), map of the frame relations (which weak/strong combinations
entail which, incl. Barcan in both versions: necessary-object and possible-object).  Also: Craig's tree
interpolant on larger trees is a clean-up GAP the user wants filled (most appropriate Craig for the setting),
`docs/v12-cleanup.md` §5.

**Why:** the user wants the system's proof theory, not just soundness/completeness, and these are the
selling points for a write-up.

**How to apply:** don't start these before the extension completeness work is done unless asked; when
one comes up, read the repo doc first and keep it updated rather than this file. See
[[qml-v12-semantics]] and [[qml-roadmap]].

2026-12-07: user added a **root theorems package** (docs/v12-metatheory-todo.md §9 item 8): everything stated at the root in the base language (propositional fragment = ordinary modal logic per system, with Craig in plain □/◇; first-order K..4 needs a ⇑/◇⁰ closure lemma). Not a priority: after the final system shape and its main results.
