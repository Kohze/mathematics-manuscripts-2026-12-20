# Sharp Gaussian approximation with growing fractional chromatic number

Robin Gounder and Samuel Schmidt · Research preprint · 20 December 2026

[Paper](Fractional-Color-Gaussian.pdf) · [LaTeX](Fractional-Color-Gaussian.tex) · [Version 3 release](https://github.com/Kohze/fractional-color-gaussian/releases/tag/v0.3.0)

We study the worst scalar Wasserstein-1 error for the centered sum divided by the square root of the vertex count n. Each vertex has absolute moment of fixed order p > 2 bounded by one, and the normalized sum has variance one. The dependency graph has component sizes at most m and fractional chromatic number at most k, with k tending to infinity. Families indexed by disjoint sets without edges between them must be independent.

## Results

- Theorem 1 characterizes uniform normal approximation. Both A = sqrt(2 km log(k)/n) and e = k^(p−1) n^(1−p/2) must tend to zero.
- For 2 < p < 3 the exact leading error is (A + e) times the one-parameter maximum in equation (5), up to a lower order term. At every interior ratio it strictly exceeds each separate contribution.
- For p ≥ 3, put C = e^(1/(p−2)). Theorems 1 and 13 give the full leading error A G_p(C/A) up to o(A+C). Equation (31) defines G_p by a variational formula. Proposition 15 bounds the number of variables needed to approximate the limiting constant.
- Proposition 9 constructs an exactly two-valued block sum with independent coordinates on each side of a complete multipartite graph. Ordinary colorings attain the lower bounds.
- Theorem 12 proves a strict improvement over both separated predictions for every p ≥ 3 whenever C/A tends to t with 0 < t < p/(2 sqrt(p−1)), where C = e^(1/(p−2)). This includes equal scales for every such p. The proof uses aligned clique marks and a second construction with unequal side lengths.
- Theorem 16 gives a threshold for optimality of the clique construction for every p ≥ 3. It proves equality above the threshold and strict improvement over both single mechanisms below it. The threshold is bounded and defined implicitly. Its exact numerical value remains open.

Version 3 adds Sections 10–14, a revised main theorem, six additional Lean results and new exact finite checks. The immutable [first release](https://github.com/Kohze/fractional-color-gaussian/releases/tag/v0.1.0) and [second release](https://github.com/Kohze/fractional-color-gaussian/releases/tag/v0.2.0) preserve the earlier results.

These results concern a supremum over graphs. The paper does not assume that a fixed graph can realize the construction. The proof is self-contained with respect to the authors' earlier preprints.

## Reproduction

Run in this directory with standard Python 3, Lean 4.34.1 and XeLaTeX with Times New Roman and newtxmath installed.

```
python verify.py
python check.py PATH_TO_MATHLIB
xelatex -halt-on-error -interaction=nonstopmode Fractional-Color-Gaussian.tex
xelatex -halt-on-error -interaction=nonstopmode Fractional-Color-Gaussian.tex
```

The Python checks need no external packages. The Lean checker uses Git, elan and a Mathlib checkout at d13f23b723b8a846827a245b89c10fc7d3f11612 with its dependency cache and compiled imports. If needed, build the imports with `lake build Mathlib.Analysis.MeanInequalities Mathlib.Tactic.Linarith Mathlib.Tactic.Ring` in that checkout. The recorded verification used cached imports. The optional flag `--fresh` requests replay of transitive imports as well.

[Lean verification log](verification.txt) · [Exact finite checks](checks.txt) · [Review notes and limitations](REVIEW.md) · [Checksums](SHA256SUMS)

Fifteen Lean declarations verify selected steps. The probabilistic theorems have not been machine-verified or externally peer reviewed. OpenAI tools assisted with research, proof development, review, formalization and writing.
