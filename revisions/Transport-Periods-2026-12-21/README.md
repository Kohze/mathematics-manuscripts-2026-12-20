# Almost periodic transport costs and number fields

**Research draft · 21 December 2026 · 56 pages**

[Read the paper](https://github.com/Kohze/mathematics-manuscripts-2026-12-20/releases/download/transport-periods-2026-12-21/Transport-Periods.pdf) · [Complete package](https://github.com/Kohze/mathematics-manuscripts-2026-12-20/releases/download/transport-periods-2026-12-21/Transport-Periods-2026-12-21.zip) · [Lean companion](https://github.com/Kohze/mathematics-manuscripts-2026-12-20/releases/download/transport-periods-2026-12-21/Transport-Periods-Lean.zip) · [Release checksums](https://github.com/Kohze/mathematics-manuscripts-2026-12-20/releases/download/transport-periods-2026-12-21/SHA256SUMS)

## The question

How much arithmetic information is retained by the quadratic Wasserstein distance between standardized sums and a Gaussian? The observations are real and finite-valued. The support differences have integer rank m at least two. The error is measured at order n raised to −m/2. For the ordinary Gaussian the cumulants of orders three through m + 1 must vanish. With other probabilities we specify a smooth correction.

## Main claims

* **Theorems A, B and G** characterize a continuous Bohr almost periodic approximation in log n. The rational span of the support differences must be a nonzero real multiple of a number field of degree m, and this condition suffices. The resulting profile determines the underlying lattice up to the stated symmetries.
* **Theorems C and D** give the period groups. Only ranks two and three allow a period. The shortest cubic period is the logarithm of the real root above one of x³ = x + 1. Its attainment for the ordinary Gaussian requires exactly five atoms. Four work with a complete smooth correction.
* **Theorems E and F** give every frequency for the module preserved by that root, the minimum of the worst normalized arithmetic error in the shape family and its first variation. At the minimum the relative oscillation of the arithmetic term in the squared profile is about 5.63359 × 10⁻¹³.
* **Theorems H and I** address fixed averages in logarithmic time and polynomial modifications of a Gaussian kernel.
* **Theorem J** gives a dichotomy for every cubic almost periodic profile in the quadratic problem. It is periodic or has dense spectrum. In the latter case no probability on logarithmic time offsets can remove the oscillations. Section 52 also extends the four-node obstruction to infinitely many cubic fields.

Page two provides an example with explicit equations for the weights. Rounding them can change the asymptotic order. The oscillation refers to the limiting lattice term, and is much smaller than the available finite-size bound at many sample sizes.

## Verification

The [Lean guide](lean/README.md) describes the 33 modules and 190 checked results. Lean verifies the two arithmetic lower bounds from the unit equations, the obstruction under the eigenvector and moment equations, and the five-point construction including the complex inverse-covariance identity. The correspondence with transport periods and the remaining analytic results need independent review.

Run the rational certificate of Section 28 with standard Python. The separate interval calculations of Sections 40–42 use Python-FLINT 0.9.0. Their recorded outputs are `checks.txt` and `oscillation.txt`.

```sh
python verify.py
python oscillation.py
```

The [earlier six-paper edition](https://github.com/Kohze/mathematics-manuscripts-2026-12-20/releases/tag/transport-audit-2026-12-21) and the [golden-ratio threshold note](https://github.com/Kohze/mathematics-manuscripts-2026-12-20/releases/tag/golden-threshold-2026-12-21) are preserved. Sections 6–11 include the bounded-error reduction used in this paper.

The PDF can be rebuilt with XeLaTeX, Times New Roman and the standard LaTeX packages imported by the source. Run XeLaTeX twice to resolve the bookmarks and links. To check the formal proofs with Elan installed, run the following from the Lean directory.

```sh
python verify.py --cache --replay
```

The source archive includes an internal SHA-256 manifest. The release manifest covers the uploaded assets, including both ZIPs. Prepared with OpenAI assistance for independent mathematical review.
