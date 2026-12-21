# Ordered Gaussian costs in the finite-support central limit theorem

Research draft for independent review. This develops [Typical projection loss](https://github.com/Kohze/mathematics-manuscripts-2026-12-20/releases/download/transport-audit-2026-12-21/Typical-Projections.pdf) and [Projection loss in the finite-support central limit theorem](https://github.com/Kohze/mathematics-manuscripts-2026-12-20/releases/download/transport-audit-2026-12-21/Projection-Loss.pdf). Earlier drafts remain unchanged.

## Reading paths

- For an explicit obstruction to determining higher costs from the quadratic limit, read Sections 12 and 15. The inequality for the two ordered Gaussian problems uses only elementary algebra and Gaussian integration. The fixed-law realization also requires the preceding papers.
- Theorem D proves a reduction from separated waves to an ordered optimization on independent circles. Sections 3–8 can be read independently of the example construction.
- Theorem A transfers to one fixed finite-support law on selected subsequences. Section 9 explains how the net of targets must be enlarged.
- For measurable schedules, Sections 10–11 prove stability and Sections 16–17 describe the limit optimizer. Section 18 gives a backward recursion.

There is no claim to classify all possible frequency configurations. The limiting argument in the typical families does not give observable sample sizes for a simulation. The results and their novelty require independent review.

## Stronger comparisons in this revision

Section 15 proves strict order for every unequal positive pair of variances at powers one and four. The Gaussian fourth-power gap is at least the minimum of (b² − a²)/128 and ab/40 for 0 < a ≤ b. At (a,b) = (1/6,1) the certified interval expands to [3.275,3.342]. The section also gives a qualitative fourth-power criterion for the scalar problem with general independent identically distributed inputs.

The collection’s Lean package proves the Gaussian fourth-power gap and endpoints for integrals and infima on the product of two standard Gaussian measures. The proof of the first-power comparison, the non-Gaussian discussion, and the transfer to a single finite law are in the manuscript. See the collection guide for exact scope.

## Reproduction

Run `python -B verify.py` with NumPy, SciPy and SymPy. Sample output and versions appear in `checks.txt`. The two rational bounds separate the costs rigorously. Quadrature evaluates the scalar program approximately, and the remaining tests illustrate the asymptotic scaling of the multiplier.

Run XeLaTeX twice on `Ordered-Costs.tex` with Times New Roman installed. Checksums cover the distributed files. Rebuilding the document can change its metadata.

Prepared with OpenAI assistance.
