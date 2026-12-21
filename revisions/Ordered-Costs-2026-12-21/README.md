# Ordered Gaussian costs in the finite-support central limit theorem

Research draft for independent review. This develops [Typical projection loss](https://github.com/Kohze/mathematics-manuscripts-2026-12-20/releases/tag/typical-projections-2026-12-21) and [Projection loss in the finite-support central limit theorem](https://github.com/Kohze/mathematics-manuscripts-2026-12-20/releases/tag/projection-loss-2026-12-21). Earlier drafts remain unchanged.

## Reading paths

- For an explicit obstruction to determining higher costs from the quadratic limit, read pages 1, 13 and 16. The inequality for the two ordered Gaussian problems uses only elementary algebra and Gaussian integration. The fixed-law realization also requires the preceding papers.
- Theorem D proves a reduction from separated waves to an ordered optimization on independent circles. Sections 3–8 can be read independently of the example construction.
- Theorem A transfers to one fixed finite-support law on selected subsequences. Section 9 explains how the net of targets must be enlarged.
- For measurable schedules, Sections 10–11 prove stability and Sections 16–17 describe the limit optimizer. Section 18 gives a backward recursion.

There is no claim to classify all possible frequency configurations. The limiting argument in the typical families does not give observable sample sizes for a simulation. The results and their novelty require independent review.

## Reproduction

Run `python -B verify.py` with NumPy, SciPy and SymPy. Sample output and versions appear in `checks.txt`. The two rational bounds separate the costs rigorously. Quadrature evaluates the scalar program approximately, and the remaining tests illustrate the asymptotic scaling of the multiplier.

Run XeLaTeX twice on `Ordered-Costs.tex` with Times New Roman installed. Checksums cover the distributed files. Rebuilding the document can change its metadata.

Prepared with OpenAI assistance.
