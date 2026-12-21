# An exact two-scale formula for finite-support transport costs

This 25-page research draft concerns normalized sums of independent copies of a fixed finite law in Euclidean space, including projections which can change with sample size. It builds on the Fourier method in [Projection loss](https://github.com/Kohze/mathematics-manuscripts-2026-12-20/releases/tag/projection-loss-2026-12-21) and the phase averaging in [Exact scalar transport](https://github.com/Kohze/mathematics-manuscripts-2026-12-20/releases/tag/scalar-spectrum-2026-12-21). The estimates needed for the transfer are included, without assuming the sharp comparison theorem in the first draft.

## Reading paths

- The main definitions and statements are on pages 2–4. The torus has a prescribed trigonometric density, and physical displacements are constrained to the observation plane. Section 5 gives an equivalent static formulation at every power.
- Sections 6–14 give both directions of the comparison. Section 19 treats first-power additive precision without assuming uniform integrability of the normalized displacements.
- The quadratic refinement appears in Section 15. Section 17 treats a full lattice and Section 18 gives two derivations of the difference of squared costs for different smooth references.
- The formula is an asymptotic equivalent with a varying coefficient. A fixed leading constant need not exist, and the remaining torus optimization can be difficult. No claim is made to solve it in closed form for general inputs.

## Reproduction

Run `python -B verify.py` with NumPy, SymPy and SciPy. Sample output and versions are in `checks.txt`. The script verifies exact constants and flux identities, evaluates direct product quantile integrals, checks an observation direction approaching a resonance and tests the projection of a closed current with a boundary contribution. The corrected scalar comparison uses the positive part of the one-term density and renormalization. The tail change is negligible at the order under study. The numerical tests are finite and do not establish the analytic claims.

Run XeLaTeX twice on `Vector-Cells.tex` with Times New Roman installed. Checksums cover the distributed files. The generated document metadata can change on rebuilding.

Prepared with OpenAI assistance for independent review. The proposed proofs and priority have not been independently established.
