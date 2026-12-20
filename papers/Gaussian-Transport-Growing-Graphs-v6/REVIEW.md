# Review notes and unresolved questions

## What changed

The earlier proof used a constant depending on a fixed maximum degree. The present argument keeps the degree dependence visible in connected tuples and never needs a uniform chance of observing no large vertex. The resulting bound is intended for arbitrary finite degree, with small normalized moment budget, fixed dimension and uniformly elliptic covariance.

## Attempts that fail and controls worth repeating

1. A direct union bound gives D times the small budget. That product need not vanish. Lemma 2 separates high-probability vertices and balances probability across the remaining independent colors. Section 6 uses the first moment of discarded magnitude.
2. A constant bound per scale can lose a logarithm. Revision 5 uses one power of the old support radius to sum the term of order m+1. The endpoint argument works even at k=1 and m=1. The old proof by changing the shift is superseded.
3. Annular control alone misses low-frequency errors. For instance, a centered variance-one mixture of narrow and rare broad Gaussians can have an arbitrarily large third absolute moment. Multipliers supported away from zero do not see the narrow spike of the broad component's characteristic function. Lemmas 4 and 5 include the ball at scale one.
4. Adding the path norms over all scales may lose an endpoint factor. Equation (16) bounds each stopped path first. A new increment is independent of reaching that step. It need not be independent of stopping at that step.
5. The residual mass after the last convolution is too large to move through the whole interior in one step at the required cost. The construction in section 6 borrows pairs from the already matched target marginal. For each intermediate location the conditional denominator must dominate (N+1)m. Verify domination after integrating over the residual pairs, including for overlapping balls and atomic sources.
6. Assigning the whole moment budget to rare jumps overstates the scalar constant at fixed D. The proof of Theorem 9 reserves the minimum moment forced by the variance. At D=1 the unit cap forces symmetric signs.

## Priority and independent review

The comparison includes Janisch (arXiv 2611.36519), Zhang and Xie (arXiv 2601.08184v3), Liu and Austern (arXiv 2307.04188), and references in the manuscript. A matching full theorem was not identified in this targeted search. The strongest claim to investigate is uniformity for arbitrary dependency graphs at the multivariate q+2 threshold together with the subcritical asymptotic formula. Scalar Berry–Esseen bounds and prior fixed-range results should be distinguished from it.

The independent checks within this project are AI-assisted. A fresh expert proof of Lemma 4, including the support radius, dyadic summation and the scale-dependent coefficient, would be most informative. The main open extensions are the sharp critical constant and dimension dependence. No claim of independent peer review or exhaustive novelty screening is made.

## Revision 3 checks

Equation (7) uses the weighted norm after fixing a frequency scale. The derivative estimates are now checked for the normalized curve with an explicit dependence on the inverse profile's Schwartz seminorms. Appendix A records the frequency convention and change of variables. The file UniformEstimate.lean provides a common majorant before the supremum is taken.

The exact GraphWords recursion retains contributions from all depths. A separate rational series test compares the first four orders beyond truncation for three roots and five depth budgets. Keeping just the root remainder would fail 12 of the 15 cases. The recursive identity includes all the terms. This test checks the algebra, not the analytic error rate.

## Revision 4 checks

Equation (22) sums across roots, ordered words of every permitted length, and infinitely many separated scales. The fixed-direction observable contains deterministic means. Centering costs a factor of three by Jensen because the support radius includes the expected powers as well as the realized powers. Dropping the expected powers would already fail at outcomes with zero realized support marks and a nonzero mean.

The two uses of degree are different. The cardinality bound pays for unrestricted factors. Symmetry gives a bound for the total incoming charge, needed in total_spread. Overlaps and repeated letters increase only the count on the right. The factor two is attained for regular graphs, so a uniformly smaller factor for this operator is impossible.

The exhaustive control visits all 64 labelled graphs on four vertices, all 15 nonempty supports and lengths 1 through 4. With each vertex charged in turn, 11,744 of 15,360 word inequalities were strict. Among 768 steps beginning at basis vectors and iterating three times, 232 saturated the factor-two estimate. Omitting division by D failed in 672 steps. These checks are independent of Lean and of the Fourier assumptions.

## Where the proof remains vulnerable

For the fractional argument check that the finite interpolation uses the homogeneous observable at each node, leaving the full exponential and the displacement in the kernel. A direction selected as u divided by its norm would create a multiplier singular at the origin. Fixed polynomial interpolation avoids this. Equation (22) assumes the bound on the normalized kernel cost, with the explicit Schwartz seminorm in the manuscript. The Lean proof does not convert an arbitrary frequency cutoff into that cost automatically.

## Revision 5 checks

The identity in Section 3 is exact for any cutoff. Its usefulness depends on three further properties. The cutoff is supported on sb at most one. Its complement vanishes at sb at most one half. It is determined by the old support. Starting at k=0 would invalidate the argument because the small scales need one old factor. The recursion starts at k=1 and increases at each child.

The cost of the old coefficient has to be retained on the full tree. Each node extracts a term of degree p-1. Summing only the terminal leaves of the ordinary recursion would omit internal contributions. The graph count now pays for an additional neighborhood of each last word, explaining the extra application of spread in (23).

At m=1 the lower estimate is just a bound on a difference of two translates. At k=1 the old factor is used up in the head sum and the remaining neighbor power is exactly p. These are simultaneous at p=2, outside the stated CLT but included in the integer budget. No division by a zero radius occurs.

The coefficient charge enters the majorant at index zero once, even if a different scale is used for the coefficient. It is an upper bound by the mean absolute value of the ungated child. Only the residual charges have to be summable as functions of scale. An argument that sums the coefficient bound across all scales would be invalid.

The last deletion uses the old support plus the letters of the extracted word. The counterexample in Appendix C rejects a tempting implementation that changes the cutoff to one on the whole neighborhood without enlarging the support. Its covariance is exactly -1/6 in the normalized variables. The current gate gives zero because it is deterministic in this example. This refutes that shortcut alone.

The finite checks in endpoint.py use rational arithmetic. The scale inputs include zero, equality at the cutoffs, marks between cutoffs, and a ratio exceeding 2^80. A sign reversal fails 480 of 1,836 coefficient checks. A further 56 identities use nonconstant random gate values on a path. They expand every final word and compare the extracted degree against the mean and final centered error through three orders beyond the degree of extraction. Omitting the centered residual fails 42 cases. These tests are separate from the machine-checked general bound.

## Revision 6 checks

The extended proof treats degree zero and frequency zero, real scalar dilation of either sign, repeated letters and the mean of a random polynomial. The old and final observables are homogeneous of different degrees and are interpolated separately. The constant in bounded_coefficients is fixed before the graph and scale in row_coefficients. The result bounds coefficients of ordered words. Combining repeated coordinates to recover a conventional monomial uses only a dimension and degree factor.

The independent rational check uses simplex grids, which differ from the formal existence proof by sequential interpolation. Dropping one site breaks 129 of 3,561 identities. The graph control uses two sign variables, three vertices and a rational multiplier depending only on the support size. It tests the algebra of interpolation on actual words and separately leaves the analytic cutoff to endpoint.py. Of 36 graph cases, 26 have a nonzero extracted coefficient.

A targeted comparison confirmed the exponent in Zhang and Xie, Theorem 2, version 3. At two excess moments their multivariate fixed-range upper rate is n^(-1/4) for Wasserstein orders at least two. The present preprint claims n^(-1/2) for that regime. Janisch's 2026 result concerns scalar Kolmogorov distance. Liu and Austern obtain scalar Wasserstein results with a different scope. The manuscript gives links and assumptions. This comparison cannot establish priority.

## Next review

Check the passage from the graph polynomial coefficients to the rescaled Fourier profiles. At order n and n+1 the main kernel terms are divided by the same s^(n+1). The final deletion is order zero, with no remaining divisor. An identification of the normalized bounds with the full characteristic-function residual still needs a formal proof. A separate review should check its use on the low-frequency ball in Lemma 5.

The transport coupling and extremal analysis are still outside the formal proof. This preprint has not received human peer review.
