# Exact scalar transport and the distribution of central limit errors

This research draft studies normalized sums of independent copies of one fixed real finite law. The quantities of interest are Wasserstein distances to a Gaussian or a specified positive Edgeworth reference.

## Reading paths

- Theorem 1 gives the proposed relative asymptotic formula at each sample size, with a Fourier series and an independent smooth correction. The proof in Sections 3–7 is included. The formula can also be maximized over scalar projections of a finite vector law.
- Theorems 2–4 concern a different question. Under the parameter and polynomial conditions in Sections 8–9, they describe the time distribution, tail, lower endpoint and large excursions of the scaled costs. The averaging weights are proportional to 1/n. The lower bound by a lattice minimum has a deterministic part.
- Sections 18–20 give probability families, a uniform rate criterion and a specific three-point law. The three-point example has a periodic limiting profile in log n. This example lies outside the typical excursion conclusion.

Dolgopyat and Fernando obtained a related random lattice series for a pointwise Edgeworth error. Section 2 distinguishes that result from the transport and fixed-law time averages considered here. Classical tools include Siegel's integral formula, the primitive second moment formula, Birkhoff's theorem and simultaneous Khintchine–Groshev approximation. See the references in the manuscript.

## Deterministic results in this revision

Theorem 5 proves that the finite limit set is an interval for every fixed law satisfying (14). A bounded quadratic sequence has a nondegenerate interval of limit points. Theorem 6 characterizes the three-point laws with a continuous periodic asymptotic quadratic profile by their real quadratic irrational support ratios. The sharp least possible period in log n is 2 log((1+√5)/2), attained in Section 20.

The Lean package in this collection proves planar energy reconstruction from positive integer samples, the period obstruction, sharpness with series convergence, and the moment identities of the example. The scalar asymptotic formula, orbit arguments and full three-point classification are given in the manuscript.

## Reproduction

Run `python -B verify.py` with NumPy, SciPy and SymPy. Sample output and versions appear in `checks.txt`. There are exact checks for the three-point probabilities and quadratic units. Numerical tests include an asymmetric binomial first-power cost, three-point quadratic costs, a spectral truncation, the direction of time scaling and several moment-matched families. The quantile calculations are floating point and the multinomial sums use a large central window.

Run XeLaTeX twice on `Scalar-Spectrum.tex` with Times New Roman installed. Checksums cover the distributed files. Rebuilding the document can change its metadata.

Prepared with OpenAI assistance for independent review. Computations do not establish the analytic results or priority.
