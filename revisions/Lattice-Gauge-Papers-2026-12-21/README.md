# Lattice gauge theory papers of 21 December 2026

**Robin Gounder** (Vaionex Corporation) and **Samuel Schmidt** (Vaionex Corporation and Cornell University).

Correspondence may be sent to [robin@vaionex.com](mailto:robin@vaionex.com).

This edition contains 2 manuscripts and notes totaling 18 pages. Each paper uses the LaTeX article class, Latin Modern type and monochrome figures or tables. The date, author order, affiliations, contact, abstract and keywords appear in each PDF. The paper guides describe the verification scope and link earlier editions.

[GitHub release](https://github.com/Kohze/mathematics-manuscripts-2026-12-20/releases/tag/lattice-gauge-papers-2026-12-21) · [Complete package](https://github.com/Kohze/mathematics-manuscripts-2026-12-20/releases/download/lattice-gauge-papers-2026-12-21/Lattice-Gauge-Papers-2026-12-21.zip) · [BibTeX](https://github.com/Kohze/mathematics-manuscripts-2026-12-20/releases/download/lattice-gauge-papers-2026-12-21/citations.bib) · [Inventory](https://github.com/Kohze/mathematics-manuscripts-2026-12-20/releases/download/lattice-gauge-papers-2026-12-21/inventory.json)

## Contents

| Manuscript | Pages | Source | Details |
| --- | ---: | --- | --- |
| [Matched-plane observations and the Wilson trace defect](https://github.com/Kohze/mathematics-manuscripts-2026-12-20/releases/download/lattice-gauge-papers-2026-12-21/MatchedPlane.pdf) | 7 | [TeX](https://github.com/Kohze/mathematics-manuscripts-2026-12-20/releases/download/lattice-gauge-papers-2026-12-21/MatchedPlane.tex) | [Guide](https://github.com/Kohze/mathematics-manuscripts-2026-12-20/tree/lattice-gauge-papers-2026-12-21/revisions/Lattice-Gauge-Papers-2026-12-21/MatchedPlane/README.md) |
| [Fourier bounds for SU(2) Wilson lattice gauge theory](https://github.com/Kohze/mathematics-manuscripts-2026-12-20/releases/download/lattice-gauge-papers-2026-12-21/WilsonSpin.pdf) | 11 | [TeX](https://github.com/Kohze/mathematics-manuscripts-2026-12-20/releases/download/lattice-gauge-papers-2026-12-21/WilsonSpin.tex) | [Guide](https://github.com/Kohze/mathematics-manuscripts-2026-12-20/tree/lattice-gauge-papers-2026-12-21/revisions/Lattice-Gauge-Papers-2026-12-21/WilsonSpin/README.md) |

The original archives are [Matched Plane](https://github.com/Kohze/matched-plane-trace/releases/tag/v1.0.0) and [Wilson Spin](https://github.com/Kohze/wilson-spin-bounds/releases/tag/v1.0.0). Their original figures, broader research histories and files remain available there. This edition presents the corresponding numerical data as tables. The Wilson notes retain their numbering from 392 to 395.

The two papers concern lattice estimates. The intermediate range of the matched-plane argument and the hypotheses needed for the proposed continuation criterion remain open.

## Files and reproduction

Download the complete ZIP and work in its extracted directory. The release asset named `SHA256SUMS` covers the individually downloadable files. The manifest inside the ZIP covers every file in the collection except the manifest itself. The JSON inventory gives the source and PDF hashes, bibliographic information, proof locations and links to preceding versions.

With Python 3.9 or later, `python verify.py` checks the internal hashes. Use `python verify.py --compile` to compile each paper three times with pdfLaTeX in a temporary directory. A full TeX Live or MiKTeX installation with Latin Modern, AMS packages, mathtools, microtype, booktabs, geometry, hyperref and TikZ suffices. The TeX sources include their bibliographies. PDF timestamps and TeX versions can change the rebuilt bytes.

Use `python verify.py --checks` to run the Wilson integer certificates. Use `python verify.py --gpu` to recompute the two numerical examples in temporary folders. The latter requires CuPy, CUDA, NumPy and Matplotlib. The recorded values were reproduced on a GeForce RTX 4090. Floating point data may vary with hardware and libraries.

The two Lake projects pin Lean 4.34.1 and the mathlib revision in their configuration files. Run `python verify.py --lean --cache` with Elan and Git to fetch the dependencies and check the Lean files. The verification records cover 11 named results in MatchedPlane and 30 in the Wilson package, including supporting material. Of those 30, the four manuscript notes account for 18.

## Verification limits

OpenAI tools assisted with mathematical development, computation and manuscript preparation. The original disclosures and qualifications are retained in the papers. These are research preprints. Independent mathematical review and assessment of priority remain outstanding. The formal companions cover the precise declarations listed in their verification reports. They do not prove the full manuscripts. Computational checks concern only their specified identities, inequalities or examples.
