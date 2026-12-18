# Lean companions to arXiv papers

Lean 4 proofs that accompany research papers, one directory per paper, named after its arXiv number.

| arXiv | Paper | Lean follows | Directory | Library |
| --- | --- | --- | --- | --- |
| [2611.18498](https://arxiv.org/abs/2611.18498) | A Common Improved Bound for Asymmetric TSP and Path TSP | v1 | [2611.18498](2611.18498/) | `ATSP` |
| [2612.22610](https://arxiv.org/abs/2612.22610) | Tight Approximation Bounds for Group Steiner Tree and Directed Steiner Tree | v2 | [2612.22610](2612.22610/) | `GroupSteiner`, `DirectedSteiner` |

Each directory is a Lake project of its own, with its own Lean and Mathlib version. Its README says what is proved, what is
assumed from the literature and what is still missing. Its `docs/paper-map.md` compares every numbered statement of the
paper with its Lean counterpart.

## What the statuses mean

| Status | Meaning |
| --- | --- |
| proved | The linked theorems together give every claim of the statement, under the paper's hypotheses and the results that the README lists under "What is assumed". |
| partial | Lean proves only some of the claims, a special case, or a weaker form. |
| assumed | Lean takes the statement as a hypothesis, usually because the paper cites it. |
| open | There is no Lean counterpart, or its proof is incomplete. |
| excluded | It was left out on purpose. The README says why. |

Assumed results are hypotheses of the theorems that need them, never axioms. A theorem with such hypotheses is proved from
them, not unconditionally, and `#print axioms` does not show them.

## Build

With [elan](https://github.com/leanprover/elan) installed:

```sh
cd 2611.18498        # or 2612.22610
lake exe cache get
lake build
```

## License

[Apache 2.0](LICENSE). Two directories contain adapted code of others, under the license files that they include:
[`2612.22610/DirectedSteiner/Ragavan`](2612.22610/DirectedSteiner/Ragavan/) (MIT) and
[`2612.22610/DirectedSteiner/Lifting`](2612.22610/DirectedSteiner/Lifting/) (Apache 2.0, with its `NOTICE`).
