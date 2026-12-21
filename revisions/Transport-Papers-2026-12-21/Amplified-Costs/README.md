# Exact transport costs for amplified central limit errors

**Robin Gounder** (Vaionex Corporation) and **Samuel Schmidt** (Vaionex Corporation and Cornell University).

Correspondence may be sent to [robin@vaionex.com](mailto:robin@vaionex.com).

21 December 2026. Research preprint, 29 pages.

[Paper](Amplified-Costs.pdf) · [LaTeX source](Amplified-Costs.tex) · [BibTeX](Amplified-Costs.bib) · [Collection release](https://github.com/Kohze/mathematics-manuscripts-2026-12-20/releases/tag/transport-papers-2026-12-21)

## Result and scope

When the first Wasserstein error grows without bound relative to the Fourier distance, a Gaussian random measure captures the ordered energy of the resonant directions. We characterize attainable displacement limits and the leading transport costs at every finite power in this regime.

The amplification hypothesis is essential. The stochastic representation, recovery constructions and transfer back to finite laws require independent review.

## How to reproduce the checks

Compile `Amplified-Costs.tex` in this directory with pdfLaTeX three times. The source is self-contained and uses the standard article class. The references are included in the file.

Run `python -B verify.py` in this directory and compare the output with [checks.txt](checks.txt). Use Python 3.11 with assertions enabled. The tested scientific Python versions are listed in the [collection guide](../README.md).

The [Lean guide](lean/README.md) maps results to their formal statements. From that folder run `python verify.py --cache --replay`. The project has 14 proof modules and 85 named declarations. These checks cover selected arguments.

## Edition and disclosure

The [earlier edition](https://github.com/Kohze/mathematics-manuscripts-2026-12-20/releases/tag/amplified-costs-2026-12-21) remains available with its original supporting material. This edition uses the standard LaTeX article class, Latin Modern type and monochrome figures or tables.

OpenAI tools assisted with mathematical development, computation and manuscript preparation. Each manuscript describes the role of this assistance. These are research preprints. Independent mathematical review and assessment of priority remain outstanding.
