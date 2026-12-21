# Sharp atom counts for moment matching and Gaussian transport

**Robin Gounder** (Vaionex Corporation) and **Samuel Schmidt** (Vaionex Corporation and Cornell University).

Correspondence may be sent to [robin@vaionex.com](mailto:robin@vaionex.com).

21 December 2026. Research preprint, 53 pages.

[Paper](Transport-Design.pdf) · [LaTeX source](Transport-Design.tex) · [BibTeX](Transport-Design.bib) · [Collection release](https://github.com/Kohze/mathematics-manuscripts-2026-12-20/releases/tag/transport-papers-2026-12-21)

## Result and scope

We count how many sites from an arbitrary dense set suffice for matching interior moment data under translations, scalar dilations or lower triangular changes of coordinates. Generic lower bounds on countable sets match the construction. A further theorem prescribes covariance in an integer lift.

The count is generically sharp under the stated assumptions. The lift construction has its own rank and support conditions. The full existence argument requires independent review.

## How to reproduce the checks

Compile `Transport-Design.tex` in this directory with pdfLaTeX three times. The source is self-contained and uses the standard article class. The references are included in the file.

Run `python -B verify.py` in this directory and compare the output with [checks.txt](checks.txt). Use Python 3.11 with assertions enabled. The tested scientific Python versions are listed in the [collection guide](../README.md).

The [Lean guide](lean/README.md) maps results to their formal statements. From that folder run `python verify.py --cache --replay`. The project has 27 proof modules and 106 named declarations. These checks cover selected arguments.

## Edition and disclosure

The [earlier edition](https://github.com/Kohze/mathematics-manuscripts-2026-12-20/releases/tag/transport-design-2026-12-21) remains available with its original supporting material. This edition uses the standard LaTeX article class, Latin Modern type and monochrome figures or tables.

OpenAI tools assisted with mathematical development, computation and manuscript preparation. Each manuscript describes the role of this assistance. These are research preprints. Independent mathematical review and assessment of priority remain outstanding.
