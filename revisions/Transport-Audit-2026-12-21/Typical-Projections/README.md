# Typical projection loss and Gaussian limits of optimal transport displacements

Research draft, 21 December 2026. This paper uses the finite-support transport estimates in [Projection loss in the finite-support central limit theorem](https://github.com/Kohze/mathematics-manuscripts-2026-12-20/releases/download/transport-audit-2026-12-21/Projection-Loss.pdf). This edition includes a second proof of the algebraic obstruction in Appendix A.

## Claims to evaluate

- Theorem 1 describes the Gaussian limit of the normalized quadratic displacement when transport grows large relative to the Fourier distance.
- Theorem 2 concerns natural parameterized families. It allows a prescribed positive semidefinite covariance on a subsequence and compares optimization before and after projection. The rank-one statement treats all fixed finite powers.
- Theorem 3 identifies five as the proposed minimum planar support size for unbounded loss and 2d+2 in higher dimensions.
- Theorem 4 gives a general parameter chart and a proof using exponential mixing. The proof uses the correlation estimate in Kleinbock and Margulis, Corollary 3.5. The target construction and thickening argument appear on pages 7-12.

The probability weights in the pentagon family must be chosen by the local implicit function. The theorem does not concern arbitrary weights or every sample size. The visit times are too large for direct numerical simulations of the effect.

## Formal scope

The Lean package in the collection proves the finite support obstruction after choosing a basis from the support. With positive weights and zero first and third moments there is a coordinate taking values in {−1, 0, 1} whenever there are at most four planar atoms or at most 2d+1 atoms in dimension d ≥ 3. This supplies a nonzero period. It also checks the injectivity calculation at the regular pentagon given the Fourier coordinates of the derivative. The analytic implication of a period, the implicit function argument and the construction of attaining examples via mixing remain informal.

## Checks and rebuilding

Run `python -B verify.py`. The output is recorded in `checks.txt` with package versions. The Fourier determinant check is exact, and the local perturbation and matrix factorization are numerical. The finite moment check counts additive relations. These calculations are independent of any claim about infinitely many visits. They neither prove the analytic estimates nor establish priority.

Run XeLaTeX twice on `Typical-Projections.tex` with Times New Roman installed. The supplied checksums cover the original files. Metadata may change on rebuilding the PDF.

Prepared with OpenAI assistance for independent review.
