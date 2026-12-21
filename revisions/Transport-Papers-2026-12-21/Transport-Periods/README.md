# Almost periodic transport costs and number fields

**Robin Gounder** (Vaionex Corporation) and **Samuel Schmidt** (Vaionex Corporation and Cornell University).

Correspondence may be sent to [robin@vaionex.com](mailto:robin@vaionex.com).

21 December 2026. Research preprint, 35 pages.

[Paper](Transport-Periods.pdf) · [LaTeX source](Transport-Periods.tex) · [BibTeX](Transport-Periods.bib) · [Collection release](https://github.com/Kohze/mathematics-manuscripts-2026-12-20/releases/tag/transport-papers-2026-12-21)

## Result and scope

After removal of lower-order smooth errors, almost periodicity of the scaled quadratic transport profile characterizes difference groups whose rational spans are real multiples of number fields. The profile recovers the lattice up to natural symmetries. We classify periods and give sharp atom counts in rank three.

The reconstruction uses the full asymptotic profile. The four-site and five-site statements refer to different smooth corrections. The general inverse theorem is an analytic claim.

## How to reproduce the checks

Compile `Transport-Periods.tex` in this directory with pdfLaTeX three times. The source is self-contained and uses the standard article class. The references are included in the file.

Run `python -B verify.py` in this directory and compare the output with [checks.txt](checks.txt). Run `python -B oscillation.py` in this directory and compare the output with [oscillation.txt](oscillation.txt). Use Python 3.11 with assertions enabled. The tested scientific Python versions are listed in the [collection guide](../README.md).

The [Lean guide](lean/README.md) maps results to their formal statements. From that folder run `python verify.py --cache --replay`. The project has 33 proof modules and 190 named declarations. These checks cover selected arguments.

## Edition and disclosure

The [earlier edition](https://github.com/Kohze/mathematics-manuscripts-2026-12-20/releases/tag/transport-periods-2026-12-21) remains available with its original supporting material. This edition uses the standard LaTeX article class, Latin Modern type and monochrome figures or tables.

OpenAI tools assisted with mathematical development, computation and manuscript preparation. Each manuscript describes the role of this assistance. These are research preprints. Independent mathematical review and assessment of priority remain outstanding.
