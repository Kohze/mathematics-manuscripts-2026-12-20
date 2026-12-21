# An exact two-scale formula for finite-support transport costs

**Robin Gounder** (Vaionex Corporation) and **Samuel Schmidt** (Vaionex Corporation and Cornell University).

Correspondence may be sent to [robin@vaionex.com](mailto:robin@vaionex.com).

21 December 2026. Research preprint, 19 pages.

[Paper](Vector-Cells.pdf) · [LaTeX source](Vector-Cells.tex) · [BibTeX](Vector-Cells.bib) · [Collection release](https://github.com/Kohze/mathematics-manuscripts-2026-12-20/releases/tag/transport-papers-2026-12-21)

## Result and scope

We propose a relative asymptotic formula for transport from normalized sums of finite-valued vectors to a Gaussian law with optional smooth corrections. A constrained torus problem and a Gaussian mean-displacement problem determine the leading cost. At the second power their contributions add in squares.

The coefficient may depend on the sample size. The separate first-variation bounds and the full two-scale asymptotic have different verification requirements.

## How to reproduce the checks

Compile `Vector-Cells.tex` in this directory with pdfLaTeX three times. The source is self-contained and uses the standard article class. The references are included in the file.

Run `python -B verify.py` in this directory and compare the output with [checks.txt](checks.txt). Use Python 3.11 with assertions enabled. The tested scientific Python versions are listed in the [collection guide](../README.md).

The [shared Lean guide](../lean/README.md) maps results to their formal statements. From that folder run `python verify.py --cache --replay`. The project has 33 proof modules and 154 named declarations across the six manuscripts. These checks cover selected arguments.

## Edition and disclosure

The [earlier edition](https://github.com/Kohze/mathematics-manuscripts-2026-12-20/releases/tag/transport-audit-2026-12-21) remains available with its original supporting material. This edition uses the standard LaTeX article class, Latin Modern type and monochrome figures or tables.

OpenAI tools assisted with mathematical development, computation and manuscript preparation. Each manuscript describes the role of this assistance. These are research preprints. Independent mathematical review and assessment of priority remain outstanding.
