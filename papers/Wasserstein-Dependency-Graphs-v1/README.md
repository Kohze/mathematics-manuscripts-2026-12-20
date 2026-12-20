# Sharp Wasserstein bounds for dependency graphs and the structure of extremal arrays

Robin Gounder and Samuel Schmidt · Research draft · 20 December 2026

[Manuscript](Wasserstein-Dependency-Graphs.pdf) · [LaTeX](Wasserstein-Dependency-Graphs.tex) · [Graph proof](CliqueGap.lean) · [Graph certificates](certificates.json)

## Status and reading order

This is a private standalone companion to the Markov manuscript. It uses a different analytic argument for dependency graphs and includes the relevant transport argument in full. Earlier drafts and GitHub releases have not been modified. The main results have been internally reviewed with AI assistance. They await independent expert evaluation. No assertion of priority is made.

* **Pages 1–2.** Theorems 1 and 2 address the optimal fixed-range multivariate rate discussed after [Zhang and Xie, Theorem 2](https://arxiv.org/pdf/2601.08184v3#page=12). The normalized hypothesis controls terminal covariance. No uniform bound on the sum of individual variances is required in Theorem 2.
* **Pages 3–12.** The low frequency estimate counts connected sets and uses a second cutoff to handle variance cancellation. The high frequency estimate removes and then restores the few vertices that would otherwise invalidate the expansion. The profile is an additive estimate on a worst-case scale. The displayed leading expectation can be zero.
* **Pages 13–19.** Theorems 8 and 11 give an exact constant and rigidity for the maximum-degree problem. Proposition 9 isolates the effect of the random clique of large observations. A five-cycle disproves the tempting substitution of clique number for the color count in the bulk covariance calculation. The rigidity statement applies to the degree-constrained supremum. It does not assert graph rigidity for every fixed dependence range.
* **Pages 20–24.** Theorem 12 treats disjoint repetitions of a prescribed finite graph. Its finite-budget constant still involves an optimization over laws. Proposition 13 gives a finite convex minimization for the large-budget slope. The certificates below are for that slope alone.
* **Pages 25–27.** Theorem 15 treats growing dependence range and gives a worst-case converse. Its qualitative scale is related to [Janson, Section 4](https://arxiv.org/pdf/2108.12263#page=7). At fourth moment and Wasserstein order two the predicted worst-case distance is of order (M+1)^(3/2)/sqrt(n) in the convergence regime. Neither this rate nor the converse applies to arbitrary graphs of growing degree.

## Questions for a mathematical referee

1. Does the support-dependent radius in the logarithmic expansion give a uniform error after summing all degrees? Check the case of extremely unequal summands.
2. Check Lemma 4 when the total marginal variance diverges. The auxiliary cutoff controls variance of the change, and the comparison of cumulants uses uncentered factors of connected tuples. Verify the small-angle argument and the strict degree cutoff for fractional p.
3. Check that the factor from reinserting large vertices in Lemma 5 is absorbed uniformly. The order of choices of the two small constants matters.
4. Verify the signed density correction and its polynomially weighted error on the clipping event. A small probability alone does not give the precision required by the ellipsoid comparison.
5. Check uniformity in Theorem 15. The block parameter is fixed before the limit over row length. The subsequent limit is over block parameters.
6. In Theorem 12 check that all covariance repairs preserve the dependency graph and strict feasibility. The product test argument preserves independence under weak limits. The five-cycle example requires the more general reserve law.
7. Compare with [Liu and Austern](https://arxiv.org/abs/2307.04188), [Fang and Koike](https://arxiv.org/abs/2205.13307), [Janisch and Lehéricy](https://doi.org/10.1007/s10959-024-01363-z), and developments since those papers. The literature search is not exhaustive.

## Formal verification

CliqueGap.lean proves the deterministic Hilbert-space inequality (9) in Lemma 10, including the loss outside isolated maximal-size complete components. Its 8 declarations include helpers. The application to centered random vectors uses the usual real Hilbert space of square integrable vectors. The transport subdirectory contains the earlier SharpTransport module and its original check. Its 13 declarations include the finite-scale dual estimate in Lemma 7. It takes the decomposition of the measures as data. The graph and transport Lean modules are independent.

Neither module formalizes the full central limit theorem, Fourier estimates, probability applications, sharp asymptotic constants or convergence threshold. The two transcripts concern the named modules under cached standard imports. The optional transitive replay and a cold build were not run.

Use Python 3.10+, Git and elan. In the extracted directory run

    git clone https://github.com/leanprover-community/mathlib4.git mathlib4
    git -C mathlib4 checkout d13f23b723b8a846827a245b89c10fc7d3f11612
    cd mathlib4
    lake exe cache get
    cd ..
    python check.py mathlib4
    python transport/check.py mathlib4

Both checkers compile with Lean 4.34.1 in a temporary directory, treat warnings as errors, check the axiom reports and replay the compiled module with leanchecker.

## Finite graph calculation

Run the following command using standard Python without optimization flags.

    python verify.py

The verifier recomputes rational bounds for p=3 on the large-budget coefficient P_H in Proposition 13. It independently enumerates every clique of the supplied graphs and verifies the primal budgets, dual inequalities, objective values and the interval width. Degree-sorted canonical forms rule out duplicates. By orbit counting the examples cover every simple graph of order 1 through 7 up to isomorphism, including disconnected and edgeless graphs.

The JSON contains integer primal roots, a common denominator and integer dual weights. The exact lower and upper objectives are stored as rational strings. In slopes.csv the decimal columns are approximations for convenient inspection. The atlas index refers to NetworkX 3.1. No optimization package is required for verification.

To generate new proposed points run these commands on a copy of the directory, as generation replaces the JSON and CSV.

    python -m pip install networkx==3.1 scipy==1.11.1 numpy==1.26.4
    python generate.py
    python verify.py

Numerical optimization can vary by platform. Only an independently checked interval counts as a certificate. No numerical example is needed for the analytic proofs.

Run XeLaTeX twice on the manuscript with Times New Roman and newtxmath installed. SHA256SUMS covers the unmodified package files except itself. The archive is local. Its checksum identifies its contents without certifying a publication date or immutability.
