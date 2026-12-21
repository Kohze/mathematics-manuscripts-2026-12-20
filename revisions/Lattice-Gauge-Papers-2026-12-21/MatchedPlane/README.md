# Matched-plane observations and the Wilson trace defect

**Robin Gounder** (Vaionex Corporation) and **Samuel Schmidt** (Vaionex Corporation and Cornell University).

Correspondence may be sent to [robin@vaionex.com](mailto:robin@vaionex.com).

21 December 2026. Research preprint, 7 pages.

[Paper](MatchedPlane.pdf) · [LaTeX source](MatchedPlane.tex) · [BibTeX](MatchedPlane.bib) · [Collection release](https://github.com/Kohze/mathematics-manuscripts-2026-12-20/releases/tag/lattice-gauge-papers-2026-12-21)

## Result and scope

We express a Wilson trace defect through matched Gaussian observations on opposite spatial planes. The formula integrates posterior cross covariances. We bound the low-precision contribution for isotropic SU(2) Wilson cubes, give a separate shared-sign example and estimate the high-precision remainder.

The intermediate precision range remains open. The finite examples and selected algebraic identities leave the full analytic problem unresolved.

## How to reproduce the checks

Compile `MatchedPlane.tex` in this directory with pdfLaTeX three times. The source is self-contained and uses the standard article class. The references are included in the file.

The [Lean source](MatchedPlane.lean) and [verification record](verification.txt) cover 11 named results on identities and bounds. They leave the full gauge argument to the paper. Run `lake update`, `lake exe cache get` and `lake env lean MatchedPlane.lean` from this folder to rebuild the checks. The Lean toolchain and mathlib revision are pinned.

[benchmarks.py](benchmarks.py) produces the [numerical data](benchmarks.json) behind the table. Use a disposable copy because it writes output beside the script. It requires CuPy, CUDA, NumPy and Matplotlib.

## Edition and disclosure

The [earlier edition](https://github.com/Kohze/matched-plane-trace/releases/tag/v1.0.0) remains available with its original supporting material. This edition uses the standard LaTeX article class, Latin Modern type and monochrome figures or tables.

OpenAI tools assisted with mathematical development, computation and manuscript preparation. The original disclosures and qualifications are retained in the papers. These are research preprints. Independent mathematical review and assessment of priority remain outstanding.
