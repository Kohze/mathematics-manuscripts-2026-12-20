# Typical projection loss and Gaussian limits of optimal transport displacements

Research draft, 21 December 2026. This paper uses the finite-support transport estimates in [Projection loss in the finite-support central limit theorem](https://github.com/Kohze/mathematics-manuscripts-2026-12-20/releases/tag/projection-loss-2026-12-21). It is a new extension, and the previous draft remains unchanged.

## Claims to evaluate

- Theorem 1 describes the Gaussian limit of the normalized quadratic displacement when transport grows large relative to the Fourier distance.
- Theorem 2 concerns natural parameterized families. It allows a prescribed positive semidefinite covariance on a subsequence and compares optimization before and after projection. The rank-one statement treats all fixed finite powers.
- Theorem 3 identifies five as the proposed minimum planar support size for unbounded loss and 2d+2 in higher dimensions.
- Theorem 4 gives a general parameter chart and a proof using exponential mixing. The proof uses the correlation estimate in Kleinbock and Margulis, Corollary 3.5. The target construction and thickening argument appear on pages 7-12.

The probability weights in the pentagon family must be chosen by the local implicit function. The theorem does not concern arbitrary weights or every sample size. The visit times are too large for direct numerical simulations of the effect.

## Checks and rebuilding

Run `python -B verify.py`. The output is recorded in `checks.txt` with package versions. The Fourier determinant check is exact, and the local perturbation and matrix factorization are numerical. The finite moment check counts additive relations. These calculations are independent of any claim about infinitely many visits. They neither prove the analytic estimates nor establish priority.

Run XeLaTeX twice on `Typical-Projections.tex` with Times New Roman installed. The supplied checksums cover the original files. Metadata may change on rebuilding the PDF.

Prepared with OpenAI assistance for independent review.
