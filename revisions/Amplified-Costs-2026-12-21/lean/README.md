# Formal companion to Amplified Costs

This is a self-contained Lean project with 14 proof modules and 85 named lemmas and theorems. It uses Lean 4.34.1 and [mathlib at the pinned revision](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612). It is a standalone package. Use its own project directory even if you have the earlier collection with the same root namespace.

## Replay

Install Elan and use Python 3.9 or newer. From this directory run

```sh
python verify.py --cache --replay
```

The cache option downloads the compiled mathlib dependencies and requires network access. The script checks the file manifest, builds the project, compares all 85 axiom reports with `Axioms.txt`, and with `--replay` invokes Lean's kernel checker on the proof modules and root. The expected axioms are `propext`, `Classical.choice` and `Quot.sound`. The corresponding direct commands, after dependency setup, are

```sh
lake build
lake env lean Check.lean
lake env leanchecker -v TransportAudit
```

## From the paper to the code

| Manuscript | Main statements | What Lean checks |
|---|---|---|
| §§13–14 | [Budget.uniform_witness](TransportAudit/Budget.lean), [Cutoff.product_error](TransportAudit/Cutoff.lean) | The stopped primitive is Lipschitz with the specified allowance. The proof includes differentiation, the [overshoot estimate](TransportAudit/Delayed.lean), triple counting and a [uniform lag estimate](TransportAudit/Lag.lean). |
| §18 | [Hessian.obstruction](TransportAudit/Hessian.lean) | A two-point obstruction to parallelism of the scaled radial Hessian on a support containing two independent vectors. |
| §§20–23 | [Derivative.split_derivative and split_improves](TransportAudit/Derivative.lean) | A right derivative theorem for a constrained infimum on a product probability space. No attainment assumption is used. It also proves eventual strict improvement under nonconstant curvature. |
| §27 | [Laplace.smaller_first](TransportAudit/Laplace.lean) | The strict inequality between the pointwise kernels after a common positive factor has been removed. |
| §29 | [EqualAxes.conditional and endpoints](TransportAudit/EqualAxes.lean) | A supporting bound for the conditional cost and the rational interval implication, given the trial inequality and enclosures. |

Every theorem has the prefix `TransportAudit.`. All theorem names appear in [Check.lean](Check.lean).

### The derivative theorem

The main formal result is a variational theorem. Write the new early component as `sqrt(t) w(x,y)`. The first variable has law μ, and the second has law ν with second moment one. Their joint law is the product. The function w is integrable and has mean y when integrated in x at fixed y. This is the constraint in equation (36) after rescaling.

1. [Harmonic](TransportAudit/Harmonic.lean) finds the unique minimizing allocation for the quadratic variation and proves the strict harmonic-mean inequality.
2. [Allocation](TransportAudit/Allocation.lean) checks feasibility of the trial allocation on a product space. It also proves the pairing identity for truncated slope tests by Fubini.
3. [Conjugate](TransportAudit/Conjugate.lean) proves compact localization and the limit of the dual maximization from local quadratic approximation and a lower growth bound. Its proof allows only linear growth at large arguments for a fixed perturbation.
4. [Envelope](TransportAudit/Envelope.lean) proves measurability, bounds and dominated convergence of the dual penalties. [Variation](TransportAudit/Variation.lean) passes through the infimum without exchanging a derivative and a minimum.
5. [Split](TransportAudit/Split.lean) applies these results to the difference quotients. [Derivative](TransportAudit/Derivative.lean) proves the right derivative of the unscaled infimum.

The assumptions in `Envelope.Shape` and `Split.Bounds` are concrete analytic properties. Section 32 of the paper gives the dictionary. The application requires equations (41)–(44), integrability, positivity and essential nonconstancy. The proof of those facts for the Gaussian heat kernel is on paper.

## Limits of this verification

The arithmetic visits, Gaussian and martingale limit arguments, transport recovery, the entire analytic response calculation, and the numerical quadrature are outside the formal proof. The separate manuscript script verifies the quadrature by integer arithmetic. The formal theorems do not establish priority, independent peer review or a complete formal proof of Theorems A–H.
