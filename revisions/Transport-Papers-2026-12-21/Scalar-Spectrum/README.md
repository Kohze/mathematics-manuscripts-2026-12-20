# Exact scalar transport and the distribution of central limit errors

**Robin Gounder** (Vaionex Corporation) and **Samuel Schmidt** (Vaionex Corporation and Cornell University).

Correspondence may be sent to [robin@vaionex.com](mailto:robin@vaionex.com).

21 December 2026. Research preprint, 20 pages.

[Paper](Scalar-Spectrum.pdf) · [LaTeX source](Scalar-Spectrum.tex) · [BibTeX](Scalar-Spectrum.bib) · [Collection release](https://github.com/Kohze/mathematics-manuscripts-2026-12-20/releases/tag/transport-papers-2026-12-21)

## Result and scope

For real finite-valued variables we express the transport error through an Edgeworth polynomial and a random Fourier series on a torus. The calculation is uniform in the observation direction of a fixed lattice law. Logarithmic sampling gives a stationary process and an attained lower endpoint.

The distributional conclusions use the stated parameter families, corrections and logarithmic sampling. The asymptotic comparison requires independent review.

## How to reproduce the checks

Compile `Scalar-Spectrum.tex` in this directory with pdfLaTeX three times. The source is self-contained and uses the standard article class. The references are included in the file.

Run `python -B verify.py` in this directory and compare the output with [checks.txt](checks.txt). Use Python 3.11 with assertions enabled. The tested scientific Python versions are listed in the [collection guide](../README.md).

The [shared Lean guide](../lean/README.md) maps results to their formal statements. From that folder run `python verify.py --cache --replay`. The project has 33 proof modules and 154 named declarations across the six manuscripts. These checks cover selected arguments.

## Edition and disclosure

The [earlier edition](https://github.com/Kohze/mathematics-manuscripts-2026-12-20/releases/tag/transport-audit-2026-12-21) remains available with its original supporting material. This edition uses the standard LaTeX article class, Latin Modern type and monochrome figures or tables.

OpenAI tools assisted with mathematical development, computation and manuscript preparation. Each manuscript describes the role of this assistance. These are research preprints. Independent mathematical review and assessment of priority remain outstanding.
