# Rates and exact transport costs for independent arrays

Research draft of 21 December 2026. This is a separate extension of the [earlier manuscript](https://github.com/Kohze/mathematics-manuscripts-2026-12-20/releases/tag/transport-2026-12-20-r2). It includes new arguments and reworks the earlier methods. The general theorems have not been independently refereed. The PDF has section bookmarks.

## Routes through the paper

| Question | Pages | Main dependency |
|---|---:|---|
| Can a candidate coefficient be beaten at fourth power? | 21 | Standalone gamma quantile expansion and a Gaussian-preserving flow |
| When is the quadratic field optimal for other powers? | 19-20 | The field classification uses Euclidean hypersurface geometry. The CLT identification also uses Theorem 2. |
| Do projection tests lose an exponent? | 27-29 | The rate proof on pages 4-11. The exact cost recovery is unnecessary. |
| What happens for a generic discrete support? | 22-23 | Theorem 1 and the monotone Khintchine-Groshev theorem |
| How much Gaussian smoothing is critical? | 25-26 | Standalone Fourier inversion and scalar rearrangement |
| What replaces the i.i.d. power theorem? | 2-3, 18, 24 | Compare the array assumptions on page 2 with the fixed-law reduction |
| Can a phase and a large jump contribute together? | 11-17 | The full subsequence and recovery proof |

## Revised edition

Appendix A gives a counterexample to using the bounded tests only along a sparse subsequence. Theorem 2 requires them over all sufficiently large rows before extraction. The Fourier normalization in (23) is explicit.

The collection's Lean package checks the general interpolation identity and the absorption inequality in Lemma 3. It proves the exact quartic integral in Section 15 for the product of two standard normal laws, including the moment recurrence and the strict improvement at 1/1000. It also checks the static quadratic splitting for translation-invariant displacement classes. The quantile expansion, the Gaussian-preserving flow and the general analytic limit theorems remain informal.

## Audit priorities

1. On page 5 the averaged finite difference must have order above the degree of the truncated logarithm of the reference. The nonlinear remainder is absorbed only after summing and choosing its coefficient small. The algebra check tests the interpolation identity on a finite range.
2. On pages 6-7 the shorter row is evaluated at the same unscaled frequency. The deficit comparison is in one direction. Page 24 gives an example where this comparison fails.
3. On pages 8-9 distinguish total variation after low filtering from the Gaussian weighted norm of the smooth correction. Small cutoff fractions for large jumps are chosen after the expansion order.
4. On pages 12-16 amplitudes can be zero. The height bound and finite support are fixed before the row limit. The displacement-kernel approximation is removed before exhausting the group. The first-moment defect at order one is a vector measure.
5. On page 17 the displacement in the projected intermediate law must be uniformly integrable in scaled power. Otherwise gluing need not give addition of costs.
6. On pages 27-29 the projection theorem concerns rates of sequences. Equation (28) uses a maximum over earlier rows as well as the current one. It gives no general same-sample linear reverse bound. The sharp tail counterexample concerns upgrading Fourier or projected first-power information to a higher power.

## Checks

Run `python -B verify.py` with assertions enabled in this directory. Versions and outputs are in `checks.txt`. The polynomial integrations use exact rational arithmetic. The scalar smoothing experiment integrates the known binomial mixture of Gaussian densities and its survival function using two quadrature orders. It does not evaluate the asymptotic Fourier series. The differences between these quadratures are empirical diagnostics and the limit comparison is not a proof.

To rebuild, run `xelatex -interaction=nonstopmode -halt-on-error Transport-Arrays.tex` twice with Times New Roman installed. The checksums describe the supplied files. A rebuilt PDF can have a different timestamp or font metadata.

The bibliography is targeted and does not establish priority. Prepared with OpenAI assistance.
