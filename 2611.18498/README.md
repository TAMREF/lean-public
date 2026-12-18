# A Common Improved Bound for Asymmetric TSP and Path TSP

Lean companion to [arXiv:2611.18498](https://arxiv.org/abs/2611.18498), version 1.
Library `ATSP`, Lean 4.32.2, Mathlib v4.32.2.

## Coverage

All main results of the paper are proved in Lean: Theorems 1.1 and 1.2, Lemma 7.2 and Corollary 7.4. The proofs start from
eleven results of the literature, which Lean takes as hypotheses ([What is assumed](#what-is-assumed)). There is no
`sorry`. Running time is out of scope: where the paper gives a polynomial-time algorithm, Lean proves that a solution
with the stated cost exists.

| Status | Count | Statements |
| --- | --- | --- |
| proved | 10 | 1.1, 1.2, 4.1, 4.2, 5.1, 5.4, 7.1–7.4 |
| partial | 13 | 3.2–3.4, 4.3, 5.2, 5.3, 5.5, 6.1, 6.2, 6.4–6.7 |
| assumed | 1 | 3.1 |
| open | 8 | 6.3, A.1–A.7 |

The main results do not depend on what is missing: their Lean proofs use only the proved parts. The
[statement map](docs/paper-map.md) says for each statement what Lean proves and what is missing.

## Main results

Here `R* = 6 + √2 + √(15 + 6√2) ≈ 12.26`, and LP is the value of the subtour relaxation, for tours or for paths.

| Paper | What it says | Lean |
| --- | --- | --- |
| Theorem 1.1, tours | For every `ε > 0` there is a tour of cost at most `(R* + ε)·LP`. The integrality ratio is at most `R*`. | [`manuscript_approximation_near_limit`](ATSP/Manuscript.lean#L132), [`manuscript_integrality_ratio`](ATSP/Manuscript.lean#L142) |
| Theorem 1.1, paths | The same for spanning `s`–`t` walks. | [`path_approximation_near_limit`](ATSP/PathMain.lean#L61), [`path_integrality_ratio`](ATSP/PathMain.lean#L84) |
| Theorem 1.2; its path half is Theorem 7.1 | A `(κ, η)` guarantee for vertebrate pairs gives the factor `3κ + η + 2` for tours, and the maximum of this and `4κ + 5 - (4κ + 4)/(2κ + η + 2)` for paths. | [`standard_vertebrate_tour`](ATSP/PathClassical.lean#L90), [`standard_vertebrate_path_transfer`](ATSP/PathClassical.lean#L101) |
| Lemma 7.2 | A bound for augmentations inside regions gives tours and paths with the stated factors. | [`regional_augmentation_original_tour`](ATSP/RegionalAugmentation.lean#L92), [`path_transfer`](ATSP/PathTransfer.lean#L97) |
| Corollary 7.4 | From Vygen's algorithm: paths of cost at most `(7 + √2 + √(25 + 10√2) + ε)·LP`, and the matching integrality ratio. | [`classical_path_approximation`](ATSP/PathClassical.lean#L137), [`classical_path_integrality`](ATSP/PathClassical.lean#L157) |

## Dependency diagram

An arrow from A to B means that the Lean proof of B uses A. Green: proved. Yellow: partial. Purple: assumed, not proved here.

```mermaid
flowchart TD
  classDef proved fill:#e4f2e8,stroke:#2f6d40,color:#173b22
  classDef partial fill:#fff4d6,stroke:#9a6b00,color:#4a3300
  classDef assumed fill:#eee8f5,stroke:#765295,color:#49315e

  A1["LP, max flow, rounding, witness<br/>TV25, Ch. 2–4 and Lemma 8.7"]
  S31["3.1 · laminar reduction<br/>and nice paths"]
  A4["Path normalization<br/>TV25, Lemmas 9.9, 9.10, 9.16"]
  A5["Regional recursion<br/>TV25, Lemma 7.13, Ex. 7.5–7.6"]
  A6["Vygen's algorithm<br/>Vyg26, Theorem 3"]

  S32["3.2 · coverage of nice paths"]
  S34["3.4 · relative-interior point"]
  S33["3.3, 4.3 · private exterior<br/>and its witness"]
  S41["4.1, 4.2 · prices and<br/>fresh backbones"]
  S52["5.2, 5.3, 5.5 · lemmas for<br/>the subtour cover"]
  S54["5.4 · walk packing"]
  S51["5.1 · subtour cover"]
  S61["6.1, 6.2 · Svensson's algorithm<br/>with passages"]
  S65["6.5–6.7 · lifting and<br/>child charge"]
  S64["6.4 · recursive augmentation<br/>for θ = 3/4"]
  S72["7.2 · two-walk bound"]
  S11["1.1 · approximation<br/>guarantees"]
  S71["1.2, 7.1 · transfer from<br/>vertebrate pairs"]
  S73["7.3 · refined bound<br/>in regions"]
  S74["7.4 · paths from<br/>Vygen's algorithm"]

  A1 --> S33
  A1 --> S34
  A1 --> S41
  A1 --> S54
  S32 --> S41
  S34 --> S52
  S52 --> S51
  S54 --> S51
  S51 --> S61
  S41 --> S65
  S33 --> S64
  S61 --> S64
  S65 --> S64
  S64 --> S11
  S31 --> S72
  A4 --> S72
  S41 --> S72
  S72 --> S11
  S72 --> S71
  A5 --> S71
  A5 --> S73
  S41 --> S73
  S72 --> S74
  S73 --> S74
  A6 --> S74

  class S41,S54,S51,S72,S11,S71,S73,S74 proved
  class S32,S34,S33,S52,S61,S65,S64 partial
  class A1,S31,A4,A5,A6 assumed
```

## What is assumed

TV25 is Traub and Vygen, [*Approximation Algorithms for Traveling Salesman
Problems*](https://www.or.uni-bonn.de/tspbook/book.pdf). Vyg26 is Vygen, [*Better approximation guarantee for Asymmetric
TSP*](https://arxiv.org/abs/2603.14334). The exact form of each assumption is explained in
[docs/external-inputs.md](docs/external-inputs.md).

| Assumed result | Source | Needed for |
| --- | --- | --- |
| [Transportation problem](ATSP/LaminarTransport.lean#L11): rational optimum and dual prices | TV25, Theorems 2.2, 3.10, 4.1 | 1.1 |
| [Linear programs](ATSP/CoverLP.lean#L18) with rational data have a rational optimum | TV25, Theorem 2.2 | 1.1 |
| [Max flow](ATSP/CoverPacking.lean#L21) of a given rational value from cut bounds | TV25, Theorem 2.5, Corollary 2.6 | 1.1 |
| [Rounding](ATSP/GateRounding.lean#L10) of a circulation within integral bounds | TV25, Theorems 3.10, 3.11 | 1.1 |
| [Witness](ATSP/QuotientWitness.lean#L88) for a connected backbone | TV25, Lemma 8.7 | 1.1 |
| [Nice paths](ATSP/Manuscript.lean#L104) in laminar instances | TV25, Lemma 7.5 | 1.1 |
| [Reduction to laminar instances](ATSP/Manuscript.lean#L113), assumed for the given instance | TV25, Theorem 7.4 | tours in 1.1, 1.2, 7.2 |
| [Path normalization](ATSP/PathNormalization.lean#L120) | TV25, Lemmas 9.9, 9.10, 9.16 | paths in 1.1, 1.2, 7.2, 7.4 |
| [Regional recursion](ATSP/VertebrateTransfer.lean#L119), standard form | TV25, Lemma 7.13 | 1.2 |
| [Regional recursion](ATSP/VertebrateTransfer.lean#L124), refined form | TV25, Exercises 7.5, 7.6 | 7.4 |
| [Vygen's algorithm](ATSP/PathClassical.lean#L132) for vertebrate pairs | Vyg26, Theorem 3 | 7.4 |

## Open items

There is no `sorry`. Not covered, most important first:

- The eleven assumed results have no Lean proof here.
- Theorem 6.4 is proved for `θ = 3/4` only. This is the value that Theorem 1.1 uses.
- Corollary 6.3 and Appendix A (A.1–A.7) have no Lean counterpart.
- Twelve more statements are partial. Most of them are proved in the form that the main proofs need, not in the form in
  which the paper states them.

## Build and check

From this directory:

```sh
lake exe cache get
lake build
```

With the LaTeX source of the paper at hand, `python3 scripts/paper_map.py --paper PATH_TO_THE_LATEX_SOURCE` compares the
statement map with it.
