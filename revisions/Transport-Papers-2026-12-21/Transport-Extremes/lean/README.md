# Formal companion to Transport Extremes

This stand-alone project uses Lean 4.34.1 and [mathlib pinned at d13f23b7](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612). It has 16 proof modules and 135 named results. Use the directory in this distribution. Other releases in the series have their own distinct projects with the same root namespace.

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

The three expected standard axioms are `propext`, `Classical.choice` and `Quot.sound`. The axiom report in this folder is part of the reproducibility record.

## What the proof establishes

The namespace is `TransportAudit.Theta` except for the integral in `TransportAudit.Transverse`. All exponents, quotients and profile functions below are real.

| Manuscript | File and theorem | Scope |
|---|---|---|
| (60) | [Transverse.planarConstant](TransportAudit/Transverse.lean) | In every transverse dimension, integrate the infinite Gaussian series over Euclidean space and simplify the quotient to π raised to (k + 2)/2. |
| (61), §§43–45 | [ThetaCore](TransportAudit/ThetaCore.lean), [ThetaDerivative](TransportAudit/ThetaDerivative.lean), [ThetaPoisson](TransportAudit/ThetaPoisson.lean) | Define the two infinite series, establish summability, continuity and the values at zero, and derive the Gaussian transformation from the mathlib Poisson summation identity. |
| §43 | [ThetaSlope](TransportAudit/ThetaSlope.lean) | Prove the telescoping comparison, differentiate both sums and prove strict monotonicity of both level functions. |
| §§44–46 | [ThetaLarge](TransportAudit/ThetaLarge.lean), [ThetaError](TransportAudit/ThetaError.lean), [ThetaEnvelope](TransportAudit/ThetaEnvelope.lean), [ThetaIntegral](TransportAudit/ThetaIntegral.lean), [ThetaRational](TransportAudit/ThetaRational.lean), [ThetaFractions](TransportAudit/ThetaFractions.lean) | Bound the large-argument tails and the small-argument transformed sums. The two denominator bounds follow by derivative comparison starting at zero. |
| (65) | [NineEighths.quotientComparison](TransportAudit/NineEighths.lean) | Both strict comparisons for every positive real argument. |
| (63) | [ThetaInverse.rootExists and recordRatio](TransportAudit/ThetaInverse.lean) | For every positive aspect parameter, the positive roots exist uniquely and their quotient lies strictly between 1 and 9/8. |
| §46 | [ThetaLimits](TransportAudit/ThetaLimits.lean), [ThetaSharp](TransportAudit/ThetaSharp.lean) | Limits giving sharpness at both ends. |
| §§42–46 | [ThetaPeak.peakOne, peakTwo, peakRatio, fixedCodimension, fixedDimension](TransportAudit/ThetaPeak.lean) | The two explicit profiles attain unique global maxima at the stated logarithmic times. The exponentiated time gap satisfies the sharp interval bound. The two limiting statements use integer dimensions. |

In the links the file name is a navigation aid. For instance the actual fully qualified name for the peak ratio is `TransportAudit.Theta.peakRatio`.

The formal proof starts at the explicit series. Deriving these series from circle transport, passing from the sample laws to the stationary cost, proving the Poisson and stable limits, and transferring the analytic peak comparison to sample-size records all require the manuscript's mathematical arguments. The numerical interval certificates in the parent directory are independent Python checks.
