# Review notes

This is a guide to independent evaluation. Separate AI-assisted reviews covered the changing laws, Fourier estimates, span optimization and finite construction. These do not replace peer review.

## Sensitive steps

1. **Arithmetic versus ordinary coupling.** The Gaussian margins force a zero offset and equal marginal variances for positive span. This uses the first nonzero wrapped characteristic moment. A joint Gaussian law would exclude the extremal coupling. Only the two margins are Gaussian. Conditional opposite quantiles optimize all call expectations simultaneously.
2. **Skewness.** An upper bound by the sum of maximal skewness and maximal lattice costs would lose the constant. The deficit in Section 3 controls the joint optimization. At the endpoint the variance-maximizing coupling has symmetric displacement, and adding common continuous noise to promote smaller margins would prohibit optimality.
3. **Changing rows.** For p below three an original block sum can have infinite third moment. In Section 4 the fourth-moment bound applies after clipping at the square root of the side size. Truncating the cubic test before passing to the empirical limit is essential. Review corrected the variance contribution in the order-three Rosenthal estimate to b times m to the power 3(2−p)/4.
4. **Moving resonances.** Section 5 requires no convergence speed for peak locations. The averaged squared-modulus defect and its second derivative converge on compact sets. Strong convexity around each limiting peak bounds its integrated mass. Uniform smoothing at the limiting span suppresses all nonzero limiting resonances. The extra Fourier cutoff is sent to infinity after taking the row limit.
5. **Exact finite laws.** The sign amplitude is adjusted separately at each type to make the grid commensurable with the same span. Both margins of the conditional binomial table must be corrected. Mixing on reserve blocks is allowed because both ingredients have identical full product marginals on each side. The variance contribution of the centered rare shifts is included before the mixing probability is chosen.
6. **Cell lower bound.** The exceptional mass may be of first-order size. Its contribution to cell oscillation is bounded by the mesh multiplied by its probability. A statement that the exceptional law is negligible in transport without this argument would be insufficient.
7. **Transition.** The upper formula uses convexity to reduce the mixture of signed corrections to one displacement. The proof of strict improvement over the pure rare term perturbs Gaussian dependence in a remote negative interval. The resulting gain can be very small and does not provide a numerical location for the transition point.

## Verification coverage

The rational certificate uses interval estimates for pi, square roots, exponential series and the omitted Gaussian tail terms. It gives a bracket for the root of equation (2). The reduction of the probabilistic constant to that root is a written proof. Further exact checks cover 19,525 finite couplings and 101 weighted binomial residue constructions.

LatticeDeficit.lean proves three polynomial difference identities, Cauchy–Schwarz for summable deficit moments indexed by integers, the bound (10) assuming the three deficit relations, the large-span arithmetic bound, a cubic identity and the final affine upper-bound implication in Section 9. The file does not establish the analytic expansion, Gaussian disintegration, the derivation of the deficit relations from the coupling, the limiting optimization or the numerical bracket. The checker compiles with warnings as errors, compares the named statements with the audit list, checks reported axioms and invokes leanchecker.

## Scope

The result applies to disjoint complete bipartite blocks with equal side sizes. Unequal or overlapping blocks, higher transport orders, and the explicit value of the critical ratio are outside this result. The paper does not assume the transport expansions of the earlier dependency-graph preprints.
