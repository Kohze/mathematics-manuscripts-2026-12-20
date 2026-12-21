# The first accumulation point of two transport spectra

**Robin Gounder** (Vaionex Corporation) and **Samuel Schmidt** (Vaionex Corporation and Cornell University).

Correspondence may be sent to [robin@vaionex.com](mailto:robin@vaionex.com).

21 December 2026. Research preprint, 22 pages.

[Paper](Transport-Spectra.pdf) · [LaTeX source](Transport-Spectra.tex) · [BibTeX](Transport-Spectra.bib) · [Collection release](https://github.com/Kohze/mathematics-manuscripts-2026-12-20/releases/tag/transport-papers-2026-12-21)

## Result and scope

We determine the low ends of two weighted transport spectra through their first accumulation points. The least cancellation threshold, approximately 0.124931866517, occurs for slopes whose continued fraction is eventually all ones. We describe rescaled joint limits and derive dimension estimates near the two accumulation points.

The low-spectrum classification uses certified interval inequalities. The symbolic and dimension arguments remain analytic. The intermediate parts of the spectra remain open.

## How to reproduce the checks

Compile `Transport-Spectra.tex` in this directory with pdfLaTeX three times. The source is self-contained and uses the standard article class. The references are included in the file.

Run `python -B verify.py` in this directory and compare the output with [checks.txt](checks.txt). Use Python 3.11 with assertions enabled. The tested scientific Python versions are listed in the [collection guide](../README.md). The interval checks use Arb through python-flint. They certify the listed bounds in the paper. The other steps require direct mathematical review.

## Edition and disclosure

This is the first archived manuscript of this result. The companion study of large Lagrange values is [available here](https://github.com/Kohze/mathematics-manuscripts-2026-12-20/releases/download/transport-papers-2026-12-21/Simultaneous-Hall.pdf).

OpenAI tools assisted with mathematical development, computation and manuscript preparation. Each manuscript describes the role of this assistance. These are research preprints. Independent mathematical review and assessment of priority remain outstanding.
