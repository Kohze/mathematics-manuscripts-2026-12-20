# First-order limits and sharp Wasserstein-1 constants for dependency graphs

Robin Gounder and Samuel Schmidt · Research preprint · 20 December 2026

[Paper](Sharp-W1-Dependency-Graphs.pdf) · [LaTeX](Sharp-W1-Dependency-Graphs.tex) · [Versioned archive](https://github.com/Kohze/sharp-w1-dependency-graphs/releases/tag/v0.1.0)

This manuscript proposes a first-order expansion in the dual Lipschitz norm under a moment assumption of order strictly between two and three. The dimension is fixed, the terminal covariance is uniformly positive definite and graph-separated families are independent. The authors make no claim of peer review or priority. OpenAI tools assisted with research, proof development, review and writing.

## Reading guide

* Theorem 1 identifies the signed error using the centered sum of large summands. Sections 2–4 prove it without relying on the [growing-degree preprint](https://github.com/Kohze/gaussian-transport-growing-graphs/releases/tag/v0.1.0).
* Theorem 2 describes every possible normalized limiting error under vertex moment caps. Section 5 gives an inversion argument and an exact-covariance construction.
* Theorem 3 gives the sharp constant and a necessary and sufficient concentration condition. The maximizing scalar radius need not be assumed unique.
* Theorem 4 characterizes the graph sequences attaining the full constant, including growing degree. Section 7 proves necessity by recovering disjoint cliques from rare joint events.
* Theorem 10 and Section 8 give a fractional coloring bound and the sharp constant for long cycles and certain bipartite graphs.

## Reproduction

Run in the directory containing the source. Use Python with SciPy, XeLaTeX with Times New Roman, newtxmath and the packages in the preamble. The controls were run with SciPy 1.11.1.

```
python verify.py
xelatex -halt-on-error -interaction=nonstopmode Sharp-W1-Dependency-Graphs.tex
xelatex -halt-on-error -interaction=nonstopmode Sharp-W1-Dependency-Graphs.tex
```

[checks.txt](checks.txt) records one run. The numerical optimizer is illustrative. The argument for the sharp constant uses a variational maximum and is independent of the optimizer. Some last digits may vary by platform. SHA256SUMS covers the six substantive files in the release archive. A rebuild may have different PDF metadata.

## Review status

See [REVIEW.md](REVIEW.md) for proof dependencies, failure modes and limitations. The arguments in this paper are mathematical proofs submitted for scrutiny. They have no Lean certification. The partial Lean supplement in the growing-degree preprint concerns a different argument.
