# Extreme values and stable laws for finite-support transport costs

**Research draft · 21 December 2026 · 71 pages**

[Read the paper](https://github.com/Kohze/mathematics-manuscripts-2026-12-20/releases/download/transport-extremes-2026-12-21/Transport-Extremes.pdf) · [Complete package](https://github.com/Kohze/mathematics-manuscripts-2026-12-20/releases/download/transport-extremes-2026-12-21/Transport-Extremes-2026-12-21.zip) · [Lean companion](https://github.com/Kohze/mathematics-manuscripts-2026-12-20/releases/download/transport-extremes-2026-12-21/Transport-Extremes-Lean.zip) · [Release checksums](https://github.com/Kohze/mathematics-manuscripts-2026-12-20/releases/download/transport-extremes-2026-12-21/SHA256SUMS)

## What is being measured?

The paper studies the Wasserstein error of standardized sums of independent copies of a finite-valued vector. The observation dimension is d. The dimension of the integer lift is m = d + k. Low-order cumulant terms must vanish or be corrected as in equation (2). The record statistic uses the distance rescaled by a fixed covolume factor and n raised to m/(2d), with n the sample size. Ordinary unscaled distances are a different statistic.

## Main claims

* **Theorems A–C** give the empirical process, an exact tail of exponent d, a positive attained lower endpoint, and an integral test for excursions.
* **Theorems D–E** give joint record heights, excursion durations and stable fluctuations of long sums. At the critical power d the constant depends on all multiples of a primitive direction. For planar quadratic transport it is π raised to m/2 in the normalization of equation (1).
* **Theorem F** locates the first and quadratic records on the same excursion. The limiting ratio of the two record sample sizes is strictly between 1 and 9/8. Both endpoints are sharp as the dimensions vary.
* **Theorem G** gives the joint laws for a single typical observation when the horizon is sampled with a second logarithmic weight.
* **Theorem H** exhibits the same profiles on deterministic windows as one period is tilted. It does not use a Poisson limit.

For example, project the uniform measure on the six vertices of a regular octahedron onto a plane. The limiting record ratio is enclosed by [1.070583015236, 1.070583015237]. This refers to n for the largest scaled W₁ divided by n for the largest scaled W₂. Convergence is in probability for a random plane or under the empirical horizon weighting of Theorem G for a fixed typical plane.

## Verification and dependencies

The [earlier six-paper edition](https://github.com/Kohze/mathematics-manuscripts-2026-12-20/releases/tag/transport-audit-2026-12-21) is preserved. The finite-size input here is [An exact two-scale formula for finite-support transport costs](https://github.com/Kohze/mathematics-manuscripts-2026-12-20/releases/download/transport-audit-2026-12-21/Vector-Cells.pdf). The dynamical inputs and their precise uses are specified in Sections 17, 29–31 and 59–60. These dependencies and all transport and probability arguments require independent review.

The [Lean guide](lean/README.md) maps the 16 proof modules to the paper. Its 135 named results include the infinite-series profile comparison, existence and uniqueness of both maxima, the open ratio bound, sharpness along integer dimensions and the planar coefficient from the Gaussian series. The Lean proof begins with the explicit series. Deriving the series from the transport problem and relating their maxima to observed records remain analytic steps.

To reproduce the seven rational enclosures in Section 56 with Python 3.9 or newer, run

```sh
python verify.py
```

The exact report is in `checks.txt`. A separate numerical experiment in Section 57 requires NumPy and SciPy. It uses binomial probabilities and quantile integrals directly. It is a floating-point check on a 23-point grid, and the final digits can vary across platforms.

```sh
python experiment.py
```

The PDF can be rebuilt with XeLaTeX, Times New Roman and the standard LaTeX packages imported by the source. Run XeLaTeX twice to resolve the bookmarks and links. To check the formal proofs with Elan installed, run the following from the Lean directory.

```sh
python verify.py --cache --replay
```

The source archive includes an internal SHA-256 manifest. The release manifest covers the uploaded assets, including both ZIPs. Prepared with OpenAI assistance for independent mathematical review.
