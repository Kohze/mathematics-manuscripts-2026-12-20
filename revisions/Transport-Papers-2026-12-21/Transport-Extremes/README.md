# Extreme values and stable laws for finite-support transport costs

**Robin Gounder** (Vaionex Corporation) and **Samuel Schmidt** (Vaionex Corporation and Cornell University).

Correspondence may be sent to [robin@vaionex.com](mailto:robin@vaionex.com).

21 December 2026. Research preprint, 44 pages.

[Paper](Transport-Extremes.pdf) · [LaTeX source](Transport-Extremes.tex) · [BibTeX](Transport-Extremes.bib) · [Collection release](https://github.com/Kohze/mathematics-manuscripts-2026-12-20/releases/tag/transport-papers-2026-12-21)

## Result and scope

We analyze large finite-support transport errors in logarithmic sample time. A primitive-direction decomposition gives the tail exponent and record profiles. One Poisson process describes extremes across powers, including a centered stable law at the critical exponent.

The distributional limits use the stated observation model and the finite-size estimates of the companion paper. Numerical quantiles are diagnostics.

## How to reproduce the checks

Compile `Transport-Extremes.tex` in this directory with pdfLaTeX three times. The source is self-contained and uses the standard article class. The references are included in the file.

Run `python -B verify.py` in this directory and compare the output with [checks.txt](checks.txt). Run `python -B experiment.py` in this directory and compare the output with [experiment.txt](experiment.txt). Use Python 3.11 with assertions enabled. The tested scientific Python versions are listed in the [collection guide](../README.md).

The [Lean guide](lean/README.md) maps results to their formal statements. From that folder run `python verify.py --cache --replay`. The project has 16 proof modules and 135 named declarations. These checks cover selected arguments.

## Edition and disclosure

The [earlier edition](https://github.com/Kohze/mathematics-manuscripts-2026-12-20/releases/tag/transport-extremes-2026-12-21) remains available with its original supporting material. This edition uses the standard LaTeX article class, Latin Modern type and monochrome figures or tables.

OpenAI tools assisted with mathematical development, computation and manuscript preparation. Each manuscript describes the role of this assistance. These are research preprints. Independent mathematical review and assessment of priority remain outstanding.
