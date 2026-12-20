# A uniform transfer gap with exponentially many low-energy states

Preprint draft, 20 December 2026. No byline has been assigned. This package was prepared with OpenAI Codex. The results have not undergone independent peer review.

## Contents

- StripeGap.pdf is the six-page manuscript.
- StripeGap.tex and the two included vector figures reproduce it with pdfLaTeX.
- StripeGap.lean is the consolidated Lean companion. It imports Mathlib only.
- lean-toolchain and lakefile.toml specify the dependency versions.
- verification.txt records the local Lean version, exact Mathlib revision, source digest, exit status, and 28 axiom reports.
- figures.py regenerates the vector figures with Python, ReportLab and Matplotlib. The data in the graph are analytic expressions.
- SHA256SUMS lists the SHA-256 digests of the other files.

## Lean

The checked compiler was Lean 4.34.1. The Mathlib revision was d13f23b723b8a846827a245b89c10fc7d3f11612. From this directory with elan and Git installed and network access for the first dependency fetch, run

    lake update
    lake exe cache get
    lake env lean StripeGap.lean

Alternatively use an existing checkout of Mathlib at that revision with the compiled library and its dependencies available. Run this from the checkout, substituting the absolute path to the source file.

    lake env lean /path/to/StripeGap.lean

The second method produced the supplied log. The source does not require the other Yang-Mills research files. The declarations use only the standard axioms reported in the log. Refer to Section 6 of the paper for the formalization boundary.

## Typesetting

With an up-to-date TeX installation including newtx, microtype and the standard AMS and graphics packages, run twice

    pdflatex -interaction=nonstopmode -halt-on-error StripeGap.tex

The included figure PDFs suffice. To regenerate them, install ReportLab and Matplotlib, run python figures.py and recompile the paper.

## Scope

The model has zero bond weights, coordinate reflection positivity, and a simple leading transfer eigenvalue at every finite transverse size. It has multiple infinite-volume Gibbs states. The manuscript addresses the stated finite-slice reading of Conjecture B in https://rstation.ai/problems/yang_mills/papers/4 (version 1). The work does not resolve the continuum Yang-Mills mass gap.
