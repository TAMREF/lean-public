# Tight Approximation Bounds for Group Steiner Tree and Directed Steiner Tree

[arXiv:2612.22610](https://arxiv.org/abs/2612.22610), Lean code follows v2.
Libraries `GroupSteiner` (Part I) and `DirectedSteiner` (Parts II and III and the
appendices). Lean 4.37.0, Mathlib v4.37.0.

## Coverage

Lean proves the approximation guarantee of Theorem 1.1 together with the
statements it rests on, the paper's unconditional size lower bounds for common
LPs, SDPs and monotone circuits (15.1, 18.1, 18.2, 20.1, 21.1–21.3), and the
reductions behind its conditional results. Two results are assumed: the size form
of SH (Hypothesis 1.4), and Dinur and Steurer's gap reduction for set cover, which
part 1 of 14.1 takes as input. There is no `sorry`, and the only axioms are
`propext`, `Classical.choice` and `Quot.sound`. Out of scope for every statement:
machine-level running time.

| Status | Count | Statements |
| --- | --- | --- |
| proved | 23 | 3.1, 3.2, 5.1, 6.1, 8.1, 9.1, 10.1, 13.3, 13.4, 15.1, 15.2, 15.3, 16.1, 17.1, 18.1, 18.2, 19.3, 20.1, 21.1, 21.2, 21.3, A.2, A.3 |
| partial | 26 | 1.1, 1.2, 1.3, 8.2, 10.2, 10.3, 11.1, 11.2, 11.3, 12.1, 12.2, 12.3, 12.4, 13.5, 13.7, 13.8, 14.1, 14.2, 15.4, 18.3, 19.1, 19.2, A.1, B.1, C.2, D.1 |
| assumed | 1 | 1.4 |
| open | 1 | 13.2 |
| excluded | 3 | 13.1, 13.6, C.1 |

The unconditional lower bounds use only proved content. 15.1 rests on 13.3–13.5,
15.2–15.4 and 16.1; of these, 13.5 is partial only for its running time, and 15.4
only for its bound on the paper's sampled consistency test, which Lean replaces by
a test of its own, so neither gap matters for 15.1. Theorem 1.1 is partial only
because of its time claim. The other partial statements are partial for one of four reasons,
listed under "Open items": a running time that Lean only counts, a conditional
exclusion that Lean leaves as the informal contrapositive of a proved transfer, a
case that Lean does not state, or a weaker form.

**Running time.** The time interface of the development (`Tradeoff.Decision`,
`Tradeoff.Algorithm`) records an algorithm's step count as a field; nothing ties
it to a machine. Transfers count honestly: the solver's declared steps, plus
explicit scans of the construction and a verification allowance. So a statement
of the form "from a solver with these steps, a decoder with those steps" is
meaningful relative to any machine model. A hardness hypothesis, however, cannot
be stated over such an interface without a uniformity predicate, since a
procedure that decides any problem in zero declared steps exists. Hypothesis 1.4
is stated relative to an abstract predicate `Uniform`, and 11.3 additionally
assumes that the programs of the reduction satisfy it. The other three
hypotheses about running time, 13.1, 13.6 and C.1, are not stated on purpose:
the results the paper derives from them are proved as transfers, with the final
contradiction left informal. That is why they are `excluded`.

**A different route to the lower bounds.** Lean proves 15.1, and with it
18.1–18.3, 19.1–19.3, 20.1 and 21.2, through a coded consistency test and the
reader of Appendix B, which rests on Ragavan's design theorem; the circuit bounds
use the Garg–Göös–Kamath–Sokolov lifting theorem in an adapted form. The paper's
own proof of 15.1 uses a sampled consistency test and copies of Lemma 10.2. Both
third-party results are proved in this directory, under their own licences; see
[`docs/provenance.md`](docs/provenance.md). As a consequence, 15.4 as the paper
states it, for its sampled test, is not formalized; Lean proves the abstract
soundness step and the bound for its own test.

## Main results

| Paper | What it says | Lean |
| --- | --- | --- |
| Theorem 1.1 | Undirected Group Steiner Tree has a deterministic polynomial-time `O(log n log k)`-approximation. | [`GroupSteiner.thm_main`](GroupSteiner/Main.lean#L21): rejection and the cost bound in full, against every feasible tree; time as a scan count. |
| Theorem 1.3 | An effectively subpolynomial approximation for Directed Steiner Tree, even on unit-cost layered acyclic graphs of degree three, implies `FPT = W[1]`. | [`DirectedSteiner.Clique.fptmain_unit`](DirectedSteiner/CliqueBarrier.lean#L62) and [`fptmain_height`](DirectedSteiner/CliqueBarrier.lean#L77): the reduction from Clique. The conclusion `FPT = W[1]` and the computability conditions are not formalized. |
| Corollary 11.3 | Under the size form of SH, the stated combinations of time and ratio in terms of `k` are impossible. | [`DirectedSteiner.Tradeoff.ktermtime`](DirectedSteiner/Product.lean#L14): proved from 1.4 relative to an abstract machine model, with one hypothesis the paper does not state. |
| Theorem 12.3 | Ratio `O(j³k^(1/j))` in deterministic time `n^(j+O(1))`. | [`DirectedSteiner.Rounding.fastup`](DirectedSteiner/Weights/Fast.lean#L31): ratio `53j³k^(1/j)`; time as a count of passes. |
| Theorem 14.1 | An exact threshold for reoptimization after a cost increase. | [`DirectedSteiner.Reopt.Cover.reopt_constant`](DirectedSteiner/Reopt/Constant.lean#L50) and the certified graphs of [`SAT.Design.reoptimization`](DirectedSteiner/Reopt/SAT.lean#L45): the constructions and their gaps; hardness and time are not formalized. |
| Theorem 15.1 | Unconditional size lower bounds for common LPs, SDPs and monotone circuits. | [`DirectedSteiner.Lower.simultaneous_models`](DirectedSteiner/Lower/Simultaneous.lean#L115): proved. |
| Corollaries 18.1, 18.2 | No polynomial-size and no quasi-polynomial-size formulation or circuit reaches the stated factors. | [`DirectedSteiner.Lower.polynomial_circuit`](DirectedSteiner/Lower/PolynomialCircuit.lean#L94) and [`circuit_frontier`](DirectedSteiner/Lower/CircuitFrontier.lean#L102): proved. |
| Corollary 18.3 | Tight bounds on layer transitions and hierarchy rounds. | [`DirectedSteiner.Lower.Flow.hierarchy_rounds`](DirectedSteiner/Lower/HierarchyDepth.lean#L45) and [`layers_basic`](DirectedSteiner/Lower/DepthBound.lean#L154): part 2 proved; the algorithm of part 1 and part 3 are not formalized. |
| Theorem 20.1 | A lower bound on the product of size and approximation exponent at each pair of limits. | [`DirectedSteiner.Lower.envsize`](DirectedSteiner/Lower/Limits.lean#L43), [`envsize_one`](DirectedSteiner/Lower/EnvelopeOne.lean#L14), [`envsize_zero`](DirectedSteiner/Lower/EnvelopeZero.lean#L13): proved. |
| Theorem 21.3 | Size lower bounds for costs one and two. | [`DirectedSteiner.Lower.singleton_first`](DirectedSteiner/Lower/SingletonFirst.lean#L139), [`singleton_vanishing`](DirectedSteiner/Lower/SingletonStrong.lean#L167), [`singleton_constant`](DirectedSteiner/Lower/SingletonStrong.lean#L208): proved. |
| Theorem D.1 | Matching time exponents for unit-cost directed tree orienteering. | [`DirectedSteiner.Rounding.Prize.exact_budget`](DirectedSteiner/Lower/OrienteeringUpper.lean#L52) and [`relaxed_budget`](DirectedSteiner/Lower/OrienteeringUpper.lean#L66): the approximation guarantees, for a noncomputable selection; the lower bound only as a recovery step. |

## Dependency diagram

```mermaid
flowchart TD
  P1["3.1, 3.2, 5.1, 6.1 · Part I lemmas"]
  S11["1.1 · undirected groups"]
  S8["8.1, 8.2, 9.1 · counting, Clique tests"]
  S13["1.2–1.3 · Clique barrier"]
  S14["1.4 · size form of SH"]
  SA["A.1–A.3 · matching vectors"]
  S10["10.1–10.3 · 3-SAT reduction"]
  S11P["11.1–11.3 · product tradeoff"]
  S12["12.1–12.4 · rounding"]
  RD["reader of Appendix B"]
  S133["13.3–13.5 · codes, list graphs"]
  S137["13.7–13.8 · decoding transfers"]
  SB["B.1 · refinements"]
  SC["C.2 · integer sums"]
  S14R["14.1–14.2 · reoptimization"]
  S152["15.2–15.4, 16.1, 17.1 · parity, trees, factors, width"]
  S151["15.1 · unconditional bounds"]
  S18["18.1–18.3 · hierarchies"]
  S19["19.1–19.3 · selection"]
  S20["20.1, 21.1–21.3 · size, two costs"]
  SD["D.1 · orienteering"]

  P1 --> S11
  S8 --> S13
  S8 --> S10
  SA --> S10
  S8 --> S133
  S10 --> S11P
  S14 --> S11P
  S10 --> S14R
  S12 --> S14R
  S10 --> SB
  S133 --> S137
  S133 --> SB
  S133 --> SC
  S133 --> S151
  RD --> S133
  S152 --> S151
  S151 --> S18
  S151 --> S19
  SB --> S18
  S152 --> SB
  S152 --> S20
  S133 --> S20
  S10 --> S20
  S10 --> S137
  SA --> SC

  classDef proved fill:#e4f2e8,stroke:#2f6d40,color:#173b22
  classDef partial fill:#fff4d6,stroke:#9a6b00,color:#4a3300
  classDef assumed fill:#eee8f5,stroke:#765295,color:#49315e
  classDef open fill:#fde2e1,stroke:#b42318,color:#5c1410
  classDef excluded fill:#f1efe8,stroke:#888780,color:#444441,stroke-dasharray:4 3
  class P1,S151,S20,RD proved
  class S11,S8,S13,SA,S10,S11P,S12,S133,S137,SB,SC,S14R,S152,S18,S19,SD partial
  class S14 assumed
```

Green boxes are proved, yellow boxes contain at least one partial statement, and
the purple box is assumed. An arrow means that the Lean proof of a statement in the
lower box uses the Lean counterpart, as listed in the statement map, of a statement
in the upper box; uses of helper lemmas do not count, and arrows that follow from
others are left out. The unnumbered box is the reader construction of Appendix B,
which B.1 takes as input and on which 13.5, and through it 15.1, build. Statements
13.1, 13.2, 13.6 and C.1 have no box, since nothing in Lean uses them.

## What is assumed

| Result | In the literature | Needed by |
| --- | --- | --- |
| Size form of SH, [`DirectedSteiner.Tradeoff.SizeSH`](DirectedSteiner/Tradeoff/Uniform.lean#L26) | A conjecture: Hypothesis 1.4 of the paper. Lean states it relative to an abstract machine predicate `Uniform`. | 11.3 |
| Gap reduction for set cover, [`DirectedSteiner.Reopt.Cover.DinurSteurer`](DirectedSteiner/Reopt/Constant.lean#L45) | Dinur and Steurer, *Analytical approach to parallel repetition*, STOC 2014, Corollary 1.5 and Section 6.2. Lean takes the gap map as input without a bound on its running time, which makes the assumption weaker than the cited result. | 14.1, part 1 |

## Open items

There is no `sorry`.

What else is missing, most important first:

1. Machine-level running time, everywhere. Time claims are counts in the
   development's step interface or in explicit scan models; see "Coverage".
2. Statement 13.2 has no Lean counterpart; only its ingredients exist (the graph of
   13.5, the zero-sum count `split_xor`, and 12.3).
3. 13.7 is proved in a weaker form: Lean's transfer handles ratios up to
   `n^(1/a^(1+ν))` for fixed `ν`, below the paper's `n^(1/a^(1+o(1)))`.
4. The exclusions that the paper derives from Hypotheses 13.1, 13.6 and C.1 are
   proved only as transfers (13.7, 13.8, C.2), and the parts of 14.1 that rely on
   SH are not derived from 1.4.
5. 15.4 for the paper's sampled consistency test; Lean proves it for its own coded
   test.
6. The LP cases of 19.1 (with binary variables) and 19.2 (with success on part of
   the inputs). Both follow by embedding an LP as a diagonal SDP, which Lean states
   only for formulations that succeed everywhere and have no binary variables.
7. Part 3 and the algorithm of part 1 of 18.3; the refinements of 11.2 (time) and
   13.2 in B.1; the time transfer of the second claim of C.2; part 1 of D.1 beyond
   its recovery step.
8. The conclusion `FPT = W[1]` of 1.3 and the computability conditions of 1.2
   and 1.3.

## Build and check

From this directory:

```sh
lake exe cache get
lake build
```

`lake build` also builds the 18 audit files under `Checks/`, which print the
kernel axioms of 1,092 exported results. Hypotheses of a theorem are visible in
its type, for example with `#check GroupSteiner.thm_main` after
`import GroupSteiner`.

[`docs/paper-map.md`](docs/paper-map.md) compares every numbered statement of the
paper with its Lean counterpart. [`docs/provenance.md`](docs/provenance.md) records
where these files come from and what was verified when they were imported.
