# The golden-ratio threshold and its rational approximations

**Robin Gounder** (Vaionex Corporation) and **Samuel Schmidt** (Vaionex Corporation and Cornell University).

Correspondence may be sent to [robin@vaionex.com](mailto:robin@vaionex.com).

21 December 2026. Research preprint, 4 pages.

[Paper](Golden-Threshold.pdf) · [LaTeX source](Golden-Threshold.tex) · [BibTeX](Golden-Threshold.bib) · [Collection release](https://github.com/Kohze/mathematics-manuscripts-2026-12-20/releases/tag/transport-papers-2026-12-21)

## Result and scope

We enclose the maximum of the golden-ratio profile in equation (65) of the parent manuscript. Interval arithmetic locates the maximizer. Exact integer calculations rule out any rational value with positive denominator at most 10^51.

The finite exclusion does not establish irrationality. The transport interpretation also needs the probability argument in the companion audit.

## How to reproduce the checks

Compile `Golden-Threshold.tex` in this directory with pdfLaTeX three times. The source is self-contained and uses the standard article class. The references are included in the file.

Run `python -B relations.py` in this directory and compare the output with [results.txt](results.txt). Use Python 3.11 with assertions enabled. The tested scientific Python versions are listed in the [collection guide](../README.md). The script imports [certify.py](certify.py). It uses Arb enclosures and integer arithmetic.

## Edition and disclosure

The [earlier edition](https://github.com/Kohze/mathematics-manuscripts-2026-12-20/releases/tag/golden-threshold-2026-12-21) remains available with its original supporting material. This edition uses the standard LaTeX article class, Latin Modern type and monochrome figures or tables.

OpenAI tools assisted with mathematical development, computation and manuscript preparation. Each manuscript describes the role of this assistance. These are research preprints. Independent mathematical review and assessment of priority remain outstanding.
