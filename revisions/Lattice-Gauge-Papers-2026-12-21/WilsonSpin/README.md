# Fourier bounds for SU(2) Wilson lattice gauge theory

**Robin Gounder** (Vaionex Corporation) and **Samuel Schmidt** (Vaionex Corporation and Cornell University).

Correspondence may be sent to [robin@vaionex.com](mailto:robin@vaionex.com).

21 December 2026. Research preprint, 11 pages.

[Paper](WilsonSpin.pdf) · [LaTeX source](WilsonSpin.tex) · [BibTeX](WilsonSpin.bib) · [Collection release](https://github.com/Kohze/mathematics-manuscripts-2026-12-20/releases/tag/lattice-gauge-papers-2026-12-21)

## Result and scope

We develop weighted Fourier estimates for SU(2) Wilson lattice gauge theory at strong coupling. The proposed zero-free radii are 25/78 for unpinned faces and 5/17 with fixed links. We study excited transfer ratios, limits of product weights and a conditional continuation criterion that permits signed contributions of zeros.

The continuation criterion requires additional information about zeros. These notes do not establish the four-dimensional continuum Yang–Mills mass gap.

## How to reproduce the checks

Compile `WilsonSpin.tex` in this directory with pdfLaTeX three times. The source is self-contained and uses the standard article class. The references are included in the file.

Run `python verify.py` from this directory for the two integer checks. For the Lean results run `lake update`, `lake exe cache get` and `lake env python verify.py --lean`. The [six Lean files](research/lean/) produce [30 axiom reports](research/verification.log). The four files for Notes 392 to 395 account for 18 of them. File 02 supplies supporting results and file 396 contains preliminary inequalities.

The [polynomial audit](research/visual/audit393.py) uses CuPy, CUDA, NumPy and Matplotlib. Use a disposable copy because it writes output files. The [30 tests](research/visual/audit393.json) cover 780 eigenvalues. The numerical audit is separate from the exact integer checks and the analytic argument.

## Edition and disclosure

The [earlier edition](https://github.com/Kohze/wilson-spin-bounds/releases/tag/v1.0.0) remains available with its original supporting material. This edition uses the standard LaTeX article class, Latin Modern type and monochrome figures or tables. Notes 392 to 395 retain their original numbers. The earlier archive includes the wider series of working notes.

OpenAI tools assisted with mathematical development, computation and manuscript preparation. The original disclosures and qualifications are retained in the papers. These are research preprints. Independent mathematical review and assessment of priority remain outstanding.
