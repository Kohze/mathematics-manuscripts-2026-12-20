# The golden-ratio cancellation threshold and the logarithmic mean

**Robin Gounder** (Vaionex Corporation) and **Samuel Schmidt** (Vaionex Corporation and Cornell University).

Correspondence may be sent to [robin@vaionex.com](mailto:robin@vaionex.com).

21 December 2026. Research preprint, 7 pages.

[Paper](Threshold-Audit.pdf) · [LaTeX source](Threshold-Audit.tex) · [BibTeX](Threshold-Audit.bib) · [Collection release](https://github.com/Kohze/mathematics-manuscripts-2026-12-20/releases/tag/transport-papers-2026-12-21)

## Result and scope

For the heavy-tailed family in Section 19 of the parent paper, we derive the scalar transport expansion and optimize the cancellation cost. The simple quotient measures the logarithmic mean of the profile. The threshold is its larger maximum.

The result concerns this family. The numerical comparison is independent of the analytic derivation.

## How to reproduce the checks

Compile `Threshold-Audit.tex` in this directory with pdfLaTeX three times. The source is self-contained and uses the standard article class. The references are included in the file.

Run `python -B direct.py` in this directory and compare the output with [direct-results.txt](direct-results.txt). Use Python 3.11 with assertions enabled. The tested scientific Python versions are listed in the [collection guide](../README.md).

## Edition and disclosure

The [earlier edition](https://github.com/Kohze/mathematics-manuscripts-2026-12-20/releases/tag/golden-threshold-2026-12-21) remains available with its original supporting material. This edition uses the standard LaTeX article class, Latin Modern type and monochrome figures or tables. The earlier title was *Does the quotient solve the minimization problem?*

OpenAI tools assisted with mathematical development, computation and manuscript preparation. Each manuscript describes the role of this assistance. These are research preprints. Independent mathematical review and assessment of priority remain outstanding.
