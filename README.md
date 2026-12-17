# Exact thresholds and sharp asymptotics for bounded star search

**Köksal Berkay Denktaş** · [ORCID 0009-0008-9261-1007](https://orcid.org/0009-0008-9261-1007)

[Manuscript PDF](paper/Denktas%20-%20Exact%20thresholds%20and%20sharp%20asymptotics%20for%20bounded%20star%20search.pdf) · [LaTeX source](paper/paper.tex) · [Lean axiom audit](Audit.lean)

[Zenodo preprint · DOI 10.5281/zenodo.25353671](https://doi.org/10.5281/zenodo.25353671)

A deterministic searcher starts at the origin of $m$ rays. A stationary target is on an unknown ray at distance between $\lambda$ and $\Lambda$. For every $m\ge2$ and normalized radius $\rho=\Lambda/\lambda\ge1$, the paper identifies the optimal competitive ratio and the corresponding canonical excursion lengths. The crossover thresholds locate the changes in the optimal schedule. The large-radius limit gives the leading constant in the gap from the unbounded optimum.

Earlier algorithms computed optimal bounded-ray strategies via the maximum reach for a given ratio. The paper gives a direct threshold characterization, proves the ordering and pointwise-limit parts of the conjecture of Bose, De Carufel, and Durocher, and supplies a counterexample and a corrected feasibility range for its unrestricted existence claim. [2015 journal article](https://doi.org/10.1016/j.tcs.2014.12.007) · [2013 preprint](https://arxiv.org/abs/1310.1048)

## Lean verification

The formalization checks the exact crossover identities, the finite-run optimum for arbitrary feasible excursions, the corrected feasibility condition, the pointwise limit, and the sharp ratio-gap constant. Section 3 of the manuscript proves the geometric reduction from continuous trajectories to finite useful excursions and treats the continuous case $\rho=1$.

With [Elan](https://lean-lang.org/install/) installed, run the following from the repository root. Lean is pinned to 4.36.0 and Mathlib to revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

~~~sh
./check.sh --fetch-cache
~~~

After fetching the Mathlib cache, `./check.sh` builds the package and compares the axiom audit with [AXIOMS.txt](AXIOMS.txt). The audited declarations use only `propext`, `Classical.choice`, and `Quot.sound`.

| File | Contents |
| --- | --- |
| [Frontiers](BoundedRay/Frontiers.lean) and [Deterministic](BoundedRay/Deterministic.lean) | Discrete reduction and exact deterministic ratio |
| [Existence](BoundedRay/Existence.lean) and [AlphaCross](BoundedRay/AlphaCross.lean) | Feasibility and crossover thresholds |
| [Pointwise](BoundedRay/Pointwise.lean) and [RatioGap](BoundedRay/RatioGap.lean) | Selected limiting profile and leading asymptotic constant |

Compile the manuscript with `latexmk -pdf -cd paper/paper.tex`. See [CITATION.cff](CITATION.cff) for citation details and [LICENSE](LICENSE) for CC BY 4.0.
