# Formal companion to Sharp atom counts for moment matching and Gaussian transport

This stand-alone project uses Lean 4.34.1 and [mathlib pinned at d13f23b7](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612). It has 27 proof modules and 106 named results. Use the directory in this distribution. Other releases in the series have their own distinct projects with the same root namespace.

## Replay

From this directory with Elan and Python 3.9 or newer installed, run

```sh
python verify.py --cache --replay
```

The cache option fetches mathlib dependencies and needs network access. The script checks the file manifest, invokes Lake, compares the axiom report for every named result and runs Lean's kernel checker on the proof modules and the root. After dependency setup the individual commands are

```sh
lake build
lake env lean Check.lean
lake env leanchecker -v TransportAudit
```

All listed results use a subset of the three standard axioms `propext`, `Classical.choice` and `Quot.sound`. The axiom report in this folder is part of the reproducibility record.

## How to inspect the scope

All names below have prefix `TransportAudit.`. Read the declarations in the source files for their exact hypotheses. The kernel checks the stated implications.

* [Grid.cubature](TransportAudit/GridCubature.lean) reduces support from at most b+d to at most b somewhere on a d-dimensional parameter cube. It assumes continuous weights, unit mass, nonnegativity, the second and fourth moment bounds in homogeneous coordinates, the two relative matrix identities and separated parameter ranges. This d is the parameter dimension called f in the paper. [Grid.translations](TransportAudit/GridTranslate.lean) uses just the coordinate second moments for translations. The proof includes [the integer grid identity](TransportAudit/GridDegree.lean), [the covering argument](TransportAudit/GridCover.lean) and [the support argument](TransportAudit/GridReduction.lean). See Sections 77–80 of the paper for the correspondence.
* [Three.three_sites](TransportAudit/TriCertified.lean) gives a positive variance and three strictly positive probabilities at every ordered triple of real sites. It proves all four moment equations, uniqueness among solutions of positive variance and the product bound with its equality case. [Three.root_data](TransportAudit/TriCertified.lean) and [Three.identify](TransportAudit/TriMoments.lean) give the closed form after translation.
* [Binary.planar](TransportAudit/BinaryBasis.lean) proves the real two-cube decomposition with nonzero coefficients and independence of four columns for every four input entries of the target. It uses the two explicit derivative columns of Section 53. The [determinant proof](TransportAudit/BinaryCertified.lean) separates zero entries and uses continuity after rescaling the two variables. The formal theorem stops before the implicit function argument for finite sites.
* [Examples.momentsFive, regularFive, momentsTen, regularTen](TransportAudit/IntegerRules.lean) check the weighted moments and independence of the evaluated polynomials on the two explicit integer configurations in Section 81.
* [Risk.from_approximation and Risk.finite_sample](TransportAudit/RiskClosure.lean) prove the exact deterministic minimax values for every sample size from the common finite-law approximation hypothesis. The [product bound](TransportAudit/RiskSample.lean) uses the explicit independent-draw expectation. The hypothesis on the model is supplied mathematically by Section 43.

The companion does not formalize the construction of the initial triangulated weights, the general regularity and implicit function arguments, the full high-dimensional third or second moment constructions, the lift and residual covariance prescriptions, the reductions from asymptotic transport theory, or the Poisson experiments. No claim of full manuscript verification is intended.
