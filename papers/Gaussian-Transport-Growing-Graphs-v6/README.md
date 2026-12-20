# Gaussian transport bounds for dependency graphs of growing degree

Revision 6 of the preprint by Robin Gounder and Samuel Schmidt, 20 December 2026.

The PDF and LaTeX source are self-contained. This draft extends the fixed-degree companion in a new direction. The earlier extremal rigidity and motif results remain in the companion. [Read the paper](Gaussian-Transport-Growing-Graphs.pdf) or download the [versioned supplement](https://github.com/Kohze/gaussian-transport-growing-graphs/releases/tag/v0.1.0). This is a research preprint with partial Lean verification. It has not been peer reviewed.

## Reading guide

- Theorem 1 gives the degree-uniform bound and the asymptotic formula. The degree includes the center vertex. Graph separation means independence of whole families.
- Lemmas 4 and 5 are the main analytic claims for expert review. In particular check the interpolation step for both cutoffs and integer degrees and check that the unit Fourier ball is included.
- Lemma 6 uses stopped paths. Step sizes grow by a factor of four. Section 6 uses only the target marginal to find enough intermediate points.
- Theorem 9 concerns the supremum over scalar rows with unit variance and a unit per-vertex moment cap. Its necessity claim is a worst-case statement.

## Reproduction

Run these commands from this directory. The paper requires XeLaTeX, Times New Roman, newtxmath and the packages named in its preamble.

    xelatex -halt-on-error Gaussian-Transport-Growing-Graphs.tex
    xelatex -halt-on-error Gaussian-Transport-Growing-Graphs.tex
    python verify.py
    python controls.py
    python endpoint.py
    python interpolation.py
    python check.py PATH_TO_MATHLIB

The Python checks use the standard library. The Lean check requires Git, elan, Lean 4.34.1 and a Mathlib checkout at d13f23b723b8a846827a245b89c10fc7d3f11612 with its dependency cache and compiled imports. If missing, build the additional imports with `lake build Mathlib.Analysis.Convex.Integral Mathlib.Analysis.Convex.SpecificFunctions.Pow` in that checkout. The checker inspects the twenty-nine sources, compiles with warnings as errors, checks the reported axioms and runs leanchecker. The recorded run replayed the twenty-nine modules using cached dependencies. To replay transitive imports as well, add --fresh.

## Formal scope

The 202 Lean theorems include the 173 from revision 5. Revision 5 uses a continuous cutoff depending only on the radius of the current support. This replaces the earlier change of shift and individual restrictions on new letters.

- Start with Kernel.integer_expansion in IntegerExpansion.lean for the exact identity, including the scale-dependent means.
- Kernel.row_extra_le bounds those means at every scale by the same first-scale charge for fixed phases.
- Kernel.integer_series in IntegerSeries.lean proves (23) for all the charges. Kernel.integer_kernel_series in IntegerKernel.lean covers measurable costs under the stated profile bounds.
- Kernel.kernel_series in RowSeries.lean covers noninteger p.

- Kernel.interpolation constructs bounded sites for all homogeneous polynomials of a fixed degree. Kernel.row_coefficients proves a uniform estimate on the coefficients of the actual extra term. See Appendix D.

Read Appendices A to D alongside FORMALIZATION.md. The concrete Fourier profile assembly, the cumulant identification and the transport construction remain outside Lean. The local estimates do not verify the full central limit theorem.

## Finite checks

verify.py recomputes certificates.json with rational arithmetic. It checks three exact finite local expansions up to cumulant order six, 58,590 instances of the path inequality and the budgets of 11 clique examples with p=4. It also checks 5,145 integer scale cases with widely separated marks and 720 marginal inequalities for graph extensions, including path, complete and star graphs.

The 5,145 earlier scale tests concern auxiliary inequalities retained for comparison. The new endpoint.py checks 1,960 cases of the support cutoff and 1,836 coefficients of the extraction identity. It also reproduces the three-vertex counterexample in Appendix C.

interpolation.py independently inverts rational evaluation matrices on a simplex grid. It checks 3,561 ordered monomials at test points and 36 evaluations of extracted graph polynomials.

A further 15 rational tests check four orders past truncation. Omitting all descendant residuals would fail 12 of these tests.

controls.py enumerates all 64 labelled graphs on four vertices, including isolated vertices and complete graphs. It tests the word bound with each position charged separately and detects the loss of degree uniformity when the normalization is omitted.

The cancellation test isolates the algebra of the recursion without assuming a small moment budget. The clique tests check the parameter constraints, not transport asymptotics. To regenerate the data use python verify.py --generate.

AI-assisted checks and a targeted literature comparison cannot establish priority or replace independent mathematical review. See REVIEW.md for the main failure modes. SHA256SUMS covers the included files except the manifest itself.
