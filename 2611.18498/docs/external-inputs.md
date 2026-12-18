# External mathematical inputs

These propositions are explicit arguments to Lean theorems. The corresponding
literature results are not implemented in this repository. The main augmentation
uses the first five inputs; nice paths, tour reduction, path normalization, and
classical transfer inputs have separate downstream uses.

TV25 refers to Traub and Vygen's [*Approximation Algorithms for Traveling
Salesman Problems*](https://www.or.uni-bonn.de/tspbook/book.pdf). Page numbers below
are printed pages in the authors' available pre-publication version. Vyg26 is
[Vygen, *Better approximation guarantee for Asymmetric TSP*, v1](https://arxiv.org/html/2603.14334v1).

| Lean input | Source | Contract and representation |
| --- | --- | --- |
| `TransportationLP` | TV25 Theorems 2.2, 3.10, 4.1; pp.25, 54–55, 66–67 | Rational transportation optimum for rational marginals and a real objective, with attained dual prices. Rational primal output uses a rational-vertex or scaled integral-transport argument. |
| `CoverLinearProgramming` | TV25 Theorem 2.2; p.25 | A rational maximizer for a feasible finite rational affine LP whose objective is bounded above, after standard free-variable and objective-sign conversion. |
| `CoverMaxFlow` | TV25 Theorem 2.5 and Corollary 2.6; pp.26–27 | A rational flow of the requested rational value from cut lower bounds. Uses denominator scaling, integral max flow, and scaling down to the requested value. |
| `BoundedCirculationRounding` | TV25 Theorems 3.10–3.11; pp.54–55 | Integral circulation between finite integral bounds, at cost no greater than a given fractional circulation. The source permits signed real costs. |
| `LaminarWitnessExistence` | TV25 Definition 8.3 and Lemma 8.7; pp.162, 164–166 | A witness for an actual connected Eulerian backbone meeting all positive nonsingleton laminar sets. Rational output follows by scaling the circulation construction. |
| `LaminarPathExistence` | TV25 Lemma 7.5; p.139 | Nice paths with minimal-container and one-entry/one-exit properties. A single global path for each endpoint pair supplies the region-indexed Lean family. |
| `StronglyLaminarReduction` | TV25 Theorem 7.4 and its proof; pp.138–139 | Same-vertex-set support reduction, exact LP equality, and cost-preserving transfer of Eulerian outputs. This is an instance-specific assumption. Its source-domain constructor requires nonnegative costs and connectivity/LP feasibility. |
| `PathNormalizationExistence` | TV25 Lemmas 9.9, 9.10, 9.16; pp.191–193, 200; LP duality and complementary slackness | Positive rational optimal support, exact arc/cost/LP embedding, ordered SCCs, a strongly laminar dual excluding both terminals, potentials, and two support paths with combined cut crossings at most two. |
| `TV25StandardRecursiveInput` | TV25 Definition 7.7, Lemmas 7.5 and 7.13; pp.139, 141, 148 | Standard regional connectivity and cost bound for one nice-path family fixed before reweighting. Internal support is derived by the boundary-weight adapter. |
| `TV25RefinedRecursiveInput` | TV25 Exercises 7.5–7.6; p.158 | Refined regional bound with `0 < δ < 1` and `(2κ+η+1−δ)δ ≤ 2−δ`. The conversion to the paper's `ρ` condition and internal support are separate deductions. |
| `Vyg26VertebrateInput` | Vyg26 Theorem 3 | The `(2,η)` guarantee for `η > 4+2√2`, with `η = α+1`. The nonsingleton hitting requirement and uncovered singleton term are retained. |

## Source domains

`Network` permits labeled parallel arcs and loops. TV25's general graph
convention permits parallel arcs and excludes loops. Loop removal preserves
cut and reachability data; rounding can handle each loop separately at an
integral bound. The circulation-rounding interface permits infinitely many
vertices but finitely many arcs, reducible to the finite endpoint set. Its
actual gated-network caller is finite and loopless.

Strongly laminar data use positive supported dual weights, rational positive
primal flow, and incoming tight-cut value one. Balance makes this equivalent
to total boundary value two. A rational optimum exists for the rational
pointed primal polyhedra even when objective coefficients are real; the optimum
value need not be rational. These representation steps remain external where
the corresponding constructor has not been formalized.

## Path normalization

Choose an optimal rational primal and restrict to its positive arc support,
retaining all vertices and original costs. Restriction and zero extension
establish equality of the original and support LP values. On that support,
choose an optimal dual minimizing the terminal potential difference before
applying Lemma 9.10 and then Lemma 9.16. Strict positive support converts
Lemma 9.9's zero-flow assertions into absence of nonadjacent SCC arcs.

The input needs distinct terminals, nonnegative real costs, and path-LP
feasibility. Completeness, metric costs, global strong connectivity, positive
LP value, and positive dual mass are not required. The returned concrete
paths already carry the combined crossing guarantee, so minimum terminal gap
need not appear as a separate field in downstream statements.

## Regional completion

The classical source fixes nice paths using the graph and laminar family,
independently of dual weights. The source contract chooses that family before
all positive reweightings and returns only balance, regional attachment, and
cost. The boundary-weight argument derives internal support: the own-region
weight does not enter proper-descendant mass, endpoint costs, or path coverage.
The literature's recursive existence and cost results remain external.
`PriorRegionalTourBound.to_completion` proves internal support, and
`standard_regional_augmentation` and `refined_regional_augmentation` prove
the parameter conversions consumed by the shared transfer.
