# Sharp atom counts for moment matching and Gaussian transport

**Research draft · 21 December 2026 · 89 pages**

[Manuscript](https://github.com/Kohze/mathematics-manuscripts-2026-12-20/releases/download/transport-design-2026-12-21/Transport-Design.pdf) | [Sources and checks](https://github.com/Kohze/mathematics-manuscripts-2026-12-20/releases/download/transport-design-2026-12-21/Transport-Design-2026-12-21.zip) | [Lean companion](https://github.com/Kohze/mathematics-manuscripts-2026-12-20/releases/download/transport-design-2026-12-21/Transport-Design-Lean.zip) | [Release checksums](https://github.com/Kohze/mathematics-manuscripts-2026-12-20/releases/download/transport-design-2026-12-21/SHA256SUMS)

## What is the question?

How many points of an arbitrary dense set suffice to give a positive cubature formula if the mean or covariance may be adjusted? What does it cost to require the points to generate a given group and to fix the remaining covariance in an integer representation?

For example, ten points of any dense subset of the plane suffice to match Gaussian moments through degree four after centering and triangular whitening. For a countable dense set drawn independently from an everywhere positive density, nine almost surely do not suffice. There is a five-site version through degree three. Sections 81–82 give explicit integer examples with rational probabilities and check that their equations are nonsingular.

## Main claims

* Write B for the dimension of polynomials through degree r in d variables. For r at least three, B − f sites suffice if f smooth local parameters of the mean and covariance are free, using triangular maps. The count is generically exact. At degree two the answer is the larger of B − f and d + 1. See Theorems A and L.
* For a dense image of the integer lattice with k extra coordinates, specifying the residual covariance costs k(k+1)/2 further sites in the generic problem when B − f is at least d + 2. Prescribing shape alone saves one. See Theorems B and C. Theorem M treats smaller counts and the restrictions imposed by a basis of differences.
* Theorem H gives generic counts for a scalar limiting transport profile with or without phase and volume. Section 39 constructs an ordinary five-atom example at the least period for each complex cubic module. Section 40 solves the complete three-site moment problem through degree four and proves the strict probability-product cap for rank two.
* Theorems E–G and I quantify instability under small changes of probability. Theorems N and O derive a marked Poisson experiment and an exact limiting minimax risk for learning the residual increment at fixed trace.
* Theorem J gives arbitrarily long successive windows displaying prescribed asymptotic profiles within one fixed finite law. Theorem K realizes vector frequency lattices up to a contracting shear, with exact smooth moments.

Use the linked guide on page 3 for the statements and dependencies. The proofs of the moment and probability results are independent of the earlier transport drafts. The applications to Wasserstein asymptotics use results of those drafts, including the [inverse theorem](https://github.com/Kohze/mathematics-manuscripts-2026-12-20/releases/download/transport-periods-2026-12-21/Transport-Periods.pdf).

## Reproduction and limits

Run `python verify.py` in the main folder with Python 3.9 or later and SymPy (tested with 1.14.0). It checks the cubic identities and determinant coefficients, the two integer designs, and rational enclosures of the Poisson threshold and selected risk factors. Output is in `checks.txt`. To compile the manuscript, run XeLaTeX twice on `Transport-Design.tex` with Times New Roman available.

From the `lean` folder, run `python verify.py --cache --replay` with Elan and Python. See [the formal companion](lean/README.md) for the scope of the 106 named results. Its 27 modules include a cubical covering proof, support reduction under explicit hypotheses, the entire three-site Gaussian formula, the binary cubic calculation, two explicit designs and a finite-sample minimax implication.

The broader existence proofs, the lift, transport and limit experiment arguments require independent mathematical review. The examples, formal checks and public timestamp do not establish priority or external validation.
