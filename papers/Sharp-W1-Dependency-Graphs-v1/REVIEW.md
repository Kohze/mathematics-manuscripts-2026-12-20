# Review notes for the first public version

The results here have undergone internal AI-assisted review. This is a guide for external scrutiny. It records no human referee verdict.

## Where a proof could fail

1. **Dependence inside the large sum.** Section 2 bounds the moment of the entire tail by balancing color loads. Simply declaring hits rare because the threshold diverges fails when the closed degree grows. The expected number of hits in the row can grow. Equation (13) also keeps track of excess hits on an arbitrary event, including events depending on the whole row.
2. **Analytic comparison.** Lemma 7 uses a real logarithm only along real rays. Bounding the complex derivative by a constant times the real tilt needs deletion of the entire neighborhood in the tilted third moment. Lemma 8 uses independent copies between partition blocks. Constants may depend on the cumulant order. Compact convergence uses local boundedness and Cauchy estimates, without summing these order-dependent constants.
3. **Fourier tail.** The relevant norm of a multiplier is the integral of the absolute inverse transform. A pointwise bound on a characteristic function alone would leave a gap. In Lemma 9 the pair term uses Young's inequality before the neighborhood average is raised to the full moment power. Concavity at exponent p minus two would give the wrong direction for a direct upper bound by an average of powers. The dyadic sum requires p below three.
4. **Inversion.** Section 5 divides by a Gaussian only pointwise. The compensated integrand is bounded by a constant times the frequency norm to power p before pairing with a Schwartz function. Testing away from the origin removes the polynomial counterterms. Escaping mass at zero and at infinity has the same zero output.
5. **Exact covariance.** The categorical shift must be centered even on the no-hit event. The background accounts for the covariance of the centered categorical law and its probability of being sampled. Rounding the number of cliques costs a factor f. The construction retains slack until the diagonal limit.
6. **Orientation.** Section 6 uses a common maximizing potential for the mixture. The argument covers singular residual Gaussian covariance. Opposite directions conflict near the origin. Distinct radii in the same direction conflict at their positive roots.
7. **Growing degree.** In Section 7 the threshold is fixed so the excess hit term is o(De). Vertex moment saturation gives a uniform upper bound for individual hit probabilities and a matching lower bound at almost all vertices. Near-complete neighborhoods follow from joint probabilities. The packing step counts external edges and allows overlaps before the maximal disjoint family is selected.
8. **Fractional coloring.** The number of colors may grow. Each vertex occurs exactly the prescribed number of times after splitting high-load classes. The original degree remains in the expansion, which explains the bounded ratio assumption in Theorem 10.

## Finite controls and remaining limits

The Python controls compare two formulas for the one-dimensional norm, check reflection and cancellation, verify rational matrix identities with two nonparallel jumps, test scalar budgets for several degrees and examine even and odd cycles. They cannot establish uniform estimates, global optimality of a numerical radius, or novelty. The strict range of p, fixed dimension and ellipticity are substantive assumptions. Some prescribed graphs have a gap between the fractional coloring bound and available clique constructions.

The self-contained proof should be reviewed independently by specialists in probability and Fourier analysis. This release has no formal verification of its theorems.
