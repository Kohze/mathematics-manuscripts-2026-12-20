# Ordered Gaussian costs in the finite-support central limit theorem

**Robin Gounder** (Vaionex Corporation) and **Samuel Schmidt** (Vaionex Corporation and Cornell University).

Correspondence may be sent to [robin@vaionex.com](mailto:robin@vaionex.com).

21 December 2026. Research preprint, 17 pages.

[Paper](Ordered-Costs.pdf) · [LaTeX source](Ordered-Costs.tex) · [BibTeX](Ordered-Costs.bib) · [Collection release](https://github.com/Kohze/mathematics-manuscripts-2026-12-20/releases/tag/transport-papers-2026-12-21)

## Result and scope

We reduce a class of multiscale Gaussian transport problems to conditional choices taken in order of increasing frequency. A fixed five-point planar law shows how a single limiting quadratic displacement law can be consistent with a range of costs at other powers.

The reduction applies to specified sequences of separated frequencies. The general analytic limit awaits independent review.

## How to reproduce the checks

Compile `Ordered-Costs.tex` in this directory with pdfLaTeX three times. The source is self-contained and uses the standard article class. The references are included in the file.

Run `python -B verify.py` in this directory and compare the output with [checks.txt](checks.txt). Use Python 3.11 with assertions enabled. The tested scientific Python versions are listed in the [collection guide](../README.md).

The [shared Lean guide](../lean/README.md) maps results to their formal statements. From that folder run `python verify.py --cache --replay`. The project has 33 proof modules and 154 named declarations across the six manuscripts. These checks cover selected arguments.

## Edition and disclosure

The [earlier edition](https://github.com/Kohze/mathematics-manuscripts-2026-12-20/releases/tag/transport-audit-2026-12-21) remains available with its original supporting material. This edition uses the standard LaTeX article class, Latin Modern type and monochrome figures or tables.

OpenAI tools assisted with mathematical development, computation and manuscript preparation. Each manuscript describes the role of this assistance. These are research preprints. Independent mathematical review and assessment of priority remain outstanding.
