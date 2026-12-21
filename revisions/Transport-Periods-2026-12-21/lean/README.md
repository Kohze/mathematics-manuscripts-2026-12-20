# Formal companion to Almost periodic transport costs and number fields

This stand-alone project uses Lean 4.34.1 and [mathlib pinned at d13f23b7](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612). It has 33 proof modules and 190 named results. Use the directory in this distribution. Other releases in the series have their own distinct projects with the same root namespace.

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

All listed results use a subset of the three standard axioms `propext`, `Classical.choice` and `Quot.sound`. The axiom report in this folder is part of the reproducibility record. The rational checks are reduced in the kernel.

## Reading the results

The objects of primary interest are the two theorems below. Their names are fully qualified. The orientation of the matrix uses a column of support differences and a transposed action on the dual column.

* [`TransportAudit.Dyadic.plasticFour`](TransportAudit/PlasticFour.lean) takes a real root and a nonreal root of the plastic polynomial, a single integer matrix with the two eigenvector identities, a nonzero support difference vector and a nonzero dual vector completed to have sum zero. For arbitrary strictly positive real probabilities of total mass one satisfying the two centered Gaussian moment equations, the reciprocal quadratic form cannot vanish. The first node is placed at zero.
* [`TransportAudit.Five.plasticFive`](TransportAudit/PlasticFive.lean) has no hypotheses. It produces the real root above one, a nonreal conjugate and five distinct observed nodes. It proves positivity, mass one, positive variance, exact third and fourth centered moment identities, the two matrix equations, positive determinant of the lifted covariance and the complex bilinear identity with its inverse. See also [`TransportAudit.Five.unique_root`](TransportAudit/FiveContraction.lean) for uniqueness of the polynomial solution inside the stated box.

| Topic | Main files | Content |
|---|---|---|
| Period lower bounds | [UnitBounds](TransportAudit/UnitBounds.lean) | For the quadratic norm alternatives and the cubic Vieta equations, bound the real root and identify the equality polynomial in the cubic case. |
| Four-node local argument | [DyadicObstruction](TransportAudit/DyadicObstruction.lean), [DyadicPencil](TransportAudit/DyadicPencil.lean), [DyadicContrasts](TransportAudit/DyadicContrasts.lean) and dependencies | Prove the contradiction from the residue hypotheses. Includes the interpolation identities, the exceptional line and all valuation cases. |
| Passage to the local field | [PlasticAlgebra](TransportAudit/PlasticAlgebra.lean), [DyadicEmbedding](TransportAudit/DyadicEmbedding.lean) and dependencies | Derive the residue conditions by normalizing the three eigenvectors. An abstract field embedding of the complex numbers into the completed algebraic closure of the 2-adics transfers the equations. No continuity is asserted for this embedding. |
| Five-node verification | [FiveSystem](TransportAudit/FiveSystem.lean), [FiveCertificate](TransportAudit/FiveCertificate.lean), [FiveProduct](TransportAudit/FiveProduct.lean), [FiveContraction](TransportAudit/FiveContraction.lean) and dependencies | Check rational polynomial estimates and prove fixed-point existence. The variables in order are the four independent probabilities and the real root. Each has radius 10⁻¹⁵. The fifth center is 1.324717957244746026. |
| Five-node interpretation | [FiveReal](TransportAudit/FiveReal.lean), [FiveLaw](TransportAudit/FiveLaw.lean), [FiveAngle](TransportAudit/FiveAngle.lean) and dependencies | Connect the equations to the actual law, the lifted covariance, and both conjugate actions. |

The five-variable validation is independent of the four-variable interval proof in the paper. It uses a matrix with entries in millionths and a first-order polynomial estimate for differences. In particular it does not depend on running either Python certificate in the parent directory.

The formal scope ends at these algebraic, metric and moment results. The reductions from a period to an integer matrix and back, the probability limits, the orbit and inverse theorems, the spectral analysis, the numerical bounds for the oscillation and the extension to other orders require the arguments in the paper.
