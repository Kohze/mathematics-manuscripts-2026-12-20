# Lattice effects and rare jumps in the mean central limit theorem for bipartite blocks

Robin Gounder and Samuel Schmidt · Research preprint · 20 December 2026

[Paper](Bipartite-Gaussian-Lattice.pdf) · [LaTeX](Bipartite-Gaussian-Lattice.tex) · [Immutable release](https://github.com/Kohze/bipartite-gaussian-lattice/releases/tag/v0.1.0)

Consider N independent blocks with two sides of m centered real variables per block, independent within each side. The two sides can be coupled arbitrarily. Each vertex has absolute moment of order p bounded by one, and the sum divided by the square root of the total vertex count has variance one. The dimension is one and both m and N tend to infinity.

## Results in the manuscript

- Theorem 1 gives the sharp limiting constants for the two extreme regimes. In the regime governed by N to the power −1/2, the constant lies strictly between 0.6163447975 and 0.6163448000. This includes every fixed p at least three.
- Theorem 2 gives the variational formula for 2 < p < 3, including the transition between the lattice and large-jump scales. It requires at most two Gaussian coupling types and one rare displacement size.
- Theorem 3 identifies an interval where the pure lattice value is optimal. The pure rare-displacement bound is strictly improved at every interior ratio. The transition point is characterized implicitly.
- Sections 2 and 3 solve a separate extremal problem for the lattice span of a normalized sum of two coupled Gaussian variables.

The proof develops the changing-block expansion directly. Its use of the classical skewness and uniform-cell functional is discussed in the paper with references to Esseen, Zolotarev and Rio. No priority claim or independent peer review is asserted.

## Reproduction

Run in this directory with standard Python 3, XeLaTeX with Times New Roman and newtxmath, and Lean 4.34.1 with the Mathlib revision and imports described below.

```
python verify.py
python check.py PATH_TO_MATHLIB
xelatex -halt-on-error -interaction=nonstopmode Bipartite-Gaussian-Lattice.tex
xelatex -halt-on-error -interaction=nonstopmode Bipartite-Gaussian-Lattice.tex
```

The Python checks need no external packages. The Lean checker uses Git, elan and a Mathlib checkout at d13f23b723b8a846827a245b89c10fc7d3f11612 with its dependency cache and compiled imports. If needed, build the imports with `lake build Mathlib.Analysis.MeanInequalities Mathlib.Tactic.Linarith Mathlib.Tactic.Ring` in that checkout. The recorded verification used cached imports. The optional flag `--fresh` requests replay of transitive imports as well.

[Lean verification log](verification.txt) · [Exact and finite checks](checks.txt) · [Review notes and limitations](REVIEW.md)

Eight Lean declarations verify partial mathematical steps. The probabilistic theorems have not been machine-verified. This preprint used OpenAI tools in research, proof development, review, formalization and writing.
