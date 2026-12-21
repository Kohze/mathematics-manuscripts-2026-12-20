# Exact transport costs for amplified central limit errors

**Research draft · 21 December 2026 · 40 pages**

[Read the paper](https://github.com/Kohze/mathematics-manuscripts-2026-12-20/releases/download/amplified-costs-2026-12-21/Amplified-Costs.pdf) · [Complete package](https://github.com/Kohze/mathematics-manuscripts-2026-12-20/releases/download/amplified-costs-2026-12-21/Amplified-Costs-2026-12-21.zip) · [Lean package](https://github.com/Kohze/mathematics-manuscripts-2026-12-20/releases/download/amplified-costs-2026-12-21/Amplified-Costs-Lean.zip) · [Release checksums](https://github.com/Kohze/mathematics-manuscripts-2026-12-20/releases/download/amplified-costs-2026-12-21/SHA256SUMS)

This paper studies finite-support central limit errors in the regime where the first Wasserstein distance divided by the Fourier distance tends to infinity. In this regime the quadratic transport energy is spread across many Fourier peaks. Reading their directions from lower to higher frequency, with durations proportional to energy, gives an optimization over Gaussian noise.

## Main results

* **Exact costs and couplings.** Theorems A, B and F give the leading cost at every finite power and identify the possible limits of displacements with converging moments. The waves may occur at comparable neighboring lengths and can alternate directions arbitrarily often.
* **A full interval at fixed covariance.** Theorems C–E show how changing the order alters the limiting cost. At rank at least two a nontrivial interval occurs at every finite power other than two. The same fixed five-point law can realize all the planar examples. This is an existence result along selected subsequences.
* **A concrete comparison.** With limiting quadratic covariance equal to the planar identity, the attainable normalized first Wasserstein costs include the entire interval [2399/2000, 6/5]. These two rational values are interior targets. The extreme values remain unknown.
* **Gaussian displacement.** Every optimal limiting displacement at a finite power greater than one other than two stays a positive Wasserstein distance from the Gaussian laws at fixed covariance of the quadratic limit and rank at least two.
* **Projection and the response at two.** Theorem G gives the leading costs of all orthogonal projections on the same scale. Theorem H computes the quadratic term of the cost improvement as the power varies through two.

## How to read and test it

The arithmetic inputs come from [Projection Loss](https://github.com/Kohze/mathematics-manuscripts-2026-12-20/releases/download/transport-audit-2026-12-21/Projection-Loss.pdf), [Typical Projections](https://github.com/Kohze/mathematics-manuscripts-2026-12-20/releases/download/transport-audit-2026-12-21/Typical-Projections.pdf) and the ordered visit construction in [Ordered Costs](https://github.com/Kohze/mathematics-manuscripts-2026-12-20/releases/download/transport-audit-2026-12-21/Ordered-Costs.pdf). The [earlier six-paper edition](https://github.com/Kohze/mathematics-manuscripts-2026-12-20/releases/tag/transport-audit-2026-12-21) is preserved. Sections 9–15 of the current paper treat the analytic wave problem separately. Sections 20–23 can be read directly from the finite Gaussian optimization in Section 5.

Use Python 3.9 or newer. The certificate requires only the standard library.

```sh
python verify.py
```

This checks the numerical enclosures in Sections 29–30 by outward-rounded integer calculations, with analytic truncation and midpoint bounds as explained in the manuscript. Compare the output with [checks.txt](checks.txt).

Build the source with XeLaTeX, Times New Roman and the usual AMS, TikZ, geometry, fontspec, hyperref, microtype, booktabs and fancyhdr packages. Two passes produce the bookmarks.

```sh
xelatex -halt-on-error Amplified-Costs.tex
xelatex -halt-on-error Amplified-Costs.tex
```

The [Lean guide](lean/README.md) maps formal statements to sections and gives replay instructions. The package checks 85 named lemmas and theorems across 14 proof modules, including the derivative of a conditional infimum under analytic hypotheses and the delayed Lipschitz bound under wave estimates.

## Review status

This is a research manuscript prepared with OpenAI assistance. The complete transport limit, the Gaussian analytic inputs and the transfer to fixed finite laws still require independent mathematical review. Lean checks precisely stated components. No claim of independent confirmation of novelty is made.
