# Sharp Wasserstein rates and moment thresholds for time-varying Markov sums

Robin Gounder and Samuel Schmidt · Research draft · 20 December 2026

[Manuscript](Markov-Wasserstein.pdf) · [LaTeX](Markov-Wasserstein.tex) · [Formal supplement](SharpTransport.lean) · [Lean transcript](verification.txt)

This standalone review package supersedes the flagship manuscript in Posterior-v7. The earlier archive is unchanged. The other papers have separate scopes. This revision is private and has no priority or peer-review certification.

## Reading guide

* Pages 1–8 handle the third-moment endpoint for W1 and convex sets. The precise hypotheses are on pages 1–2. In particular, conditional laws given the entire past are essential.
* Pages 9–13 prove bounds for higher orders using a signed expansion and a positive transport flow.
* Pages 14–17 contain the main new claim. Theorem 5 expresses the qth power of the transport distance up to an additive error uniform on the worst-case scale. The total discarded sum enters after possible cancellation. The remainder need not be small relative to the cost for every fixed law.
* Pages 18–19 determine the independent-array constant and characterize where the exceptional pth moment must concentrate for asymptotically extremal rows when q < p. The supremum permits different laws at different lengths. The result includes laws that are iid within each row.
* Pages 20–21 derive a separate asymptotic comparison near a Gaussian and give a finite-sample lower bound. The numerical table evaluates that bound only. Page 22 explains the scope of formal verification.

## Main review questions

1. Check contraction on large and small states separately in Lemma 3. Check all fractional remainders in Section 8.2, including p nonintegral and the last use of weight one. Verify that products discarded in the recursion do not require higher moments.
2. Check that the fixed complex radius yields the weighted total variation estimates for arbitrarily large fixed powers after smoothing. The signed density is only an intermediate expression. The final transport is between positive measures.
3. For Theorem 5 check the tilted prefix moment in (20), the exact exponent for the covariance ellipsoid, and the order of the uniform limit and the limit in the radius perturbation. An unspecified Gaussian lower bound would lose the leading constant.
4. For Theorem 7 check the estimate of multiple exceedances at q = p, the unavoidable bulk cost and the row-dependent law attaining the supremum. The upper rate holds at fixed controls. Lower examples need sufficiently permissive controls.
5. Seek earlier results on logarithmic improvements under a subcritical moment, especially in probability metrics, CLT asymptotic constants and Gaussian transport. The search did not establish priority. Relevant starting points include [Zhang and Xie v3, Theorem 3 and discussion](https://arxiv.org/pdf/2601.08184v3#page=21), [their later uniformly ergodic result](https://arxiv.org/abs/2609.09480v2), [Rio on asymptotic constants](https://doi.org/10.1214/ECP.v16-1609), [Bonis on independent vectors](https://arxiv.org/abs/1905.13615) and [Villani on transport duality and weighted variation](https://doi.org/10.1007/978-3-540-71050-9).

## Formal scope

The namespace MarkovRates checks the finite-scale dual argument in Lemma 6, including the cancellation of the integrated defect for overlapping balls. The theorem dual_projection assumes a segment-closed set, a pointwise attachment cost, and a decomposition into common mass and equal positive residual masses. It bounds every admissible pair of integrable potentials. The theorem dual_transport gives the ball estimate with the sharp scalar coefficient. The theorem sharp_radius proves attainment of that coefficient when p > q. The theorem atom_lower constructs an explicit admissible dual pair for a separated atom.

The supplement does not formalize Kantorovich duality, construction of the measure decomposition, the Fourier or Gaussian analytic estimates, the Markov chain results or the asymptotic conclusions. The 13 declarations include helper lemmas. Earlier scalar Lean work is independent of this supplement.

## Reproduction

Use Python 3.10 or later with Git and elan. The recorded check used Lean 4.34.1 with the Mathlib revision below and prebuilt dependencies. From the extracted package run

    git clone https://github.com/leanprover-community/mathlib4.git mathlib4
    git -C mathlib4 checkout d13f23b723b8a846827a245b89c10fc7d3f11612
    cd mathlib4
    lake exe cache get
    cd ..
    python check.py mathlib4

The script verifies the revision, compiles in a temporary directory with warnings as errors, checks the entire list of declared axiom dependencies and runs leanchecker on the new module. The optional --fresh flag additionally replays transitive imports. That option and an empty-cache rebuild were not run in this review.

To reproduce the table run

    python -m pip install mpmath==1.3.0
    python example.py

The included CSV contains the results including the asymptotic coefficient for each family. Sample sizes are symbolic inputs to a formula. No sample arrays of those sizes were generated. The evaluation repeats at 55 and 100 decimal digits and checks agreement. It is not interval arithmetic.

To regenerate the manuscript run XeLaTeX twice on Markov-Wasserstein.tex with Times New Roman and newtxmath installed. SHA256SUMS covers the unmodified package files apart from itself.

OpenAI tools assisted with the mathematical work, internal review, Lean proofs and writing.
