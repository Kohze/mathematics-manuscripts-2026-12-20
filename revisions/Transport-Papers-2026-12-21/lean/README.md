# Lean companion to six transport manuscripts

This is a partial formalization in Lean 4.34.1. The files are organized by mathematical result. All theorem names below have the prefix `TransportAudit.`. The top-level module imports every proof file. The paper-to-theorem correspondence is a human judgment and should be checked alongside the hypotheses of each declaration.

## Reproduce the checks

Install Git and Elan and use a short working path, especially on Windows. The package pins the Lean toolchain and the [mathlib commit](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612) in the manifest. The first run needs network access and room for the toolchain and library cache. No precompiled proof objects are distributed.

From the directory containing `lakefile.toml`, run the following with Python 3.9 or later.

```sh
python verify.py --cache --replay
```

The helper verifies the files against `SHA256SUMS`, fetches the library cache for the actual imports, runs the build, matches the printed axioms against `Axioms.txt` and requests kernel replay. On subsequent builds the cache flag is optional. For a direct Lake run with dependencies available, the three relevant commands are

```sh
lake build
lake env lean Check.lean
lake env leanchecker -v TransportAudit
```

The audit build uses 33 local proof modules and one import module. The 154 declarations named in `Check.lean` are lemmas and theorems, including intermediate steps. Each transitive axiom report lists only `propext`, `Classical.choice` and `Quot.sound`. There are no admitted proofs or added axioms in these sources. The replay uses the Lean kernel with imported dependencies. It checks the compiled local modules. Independent mathematical refereeing is still needed.

## What was proved

### 1. Independent arrays

[Arrays](TransportAudit/Arrays.lean) checks the general interpolation identity and range of the exponent in Lemma 3 and the subsequent absorption inequality. [Normal](TransportAudit/Normal.lean) derives the standard normal moment recurrence and evaluates the fourth power of the two-coordinate polynomial trial field in Section 15. `Arrays.gaussianQuartic` gives the polynomial in the perturbation parameter, and `Arrays.gaussianGain` proves the strict comparison at 1/1000 using actual product Gaussian integrals. The quantitative gamma quantile expansion and the construction of a Gaussian-preserving flow remain in the paper.

[Cell](TransportAudit/Cell.lean) proves `Cell.split` for a nonempty class of square-integrable displacements closed under constant translations, on a probability space. The hypothesis about translations must be justified in the respective cell models in the arrays and vector papers.

### 2. Projection loss

[Frames](TransportAudit/Frames.lean) proves `Frames.allFrames`, `obstruction`, `integralGap`, `halfObstruction` and `slope`. The update invariants hold in arbitrary finite dimension for symmetric integer updates. The parity theorem uses even updates, and the slope identity assumes the indicated inverse relations. The choice of orientations, the tower construction and the passage from these identities to transport estimates remain in the paper.

### 3. Typical projections

[Threshold](TransportAudit/Threshold.lean) proves `Support.period` using [Support](TransportAudit/Support.lean), [Axis](TransportAudit/Axis.lean) and [Triple](TransportAudit/Triple.lean). After the support contains the standard basis, positive weights and zero first and third moments force a coordinate in {−1, 0, 1} at the stated cardinalities. These are at most four atoms for dimension two and at most 2d+1 for d ≥ 3. [Pentagon](TransportAudit/Pentagon.lean) proves injectivity given the Fourier coordinates of the derivative. The change of basis, local smooth parameter choice, mixing and examples attaining the support thresholds are described in the manuscript.

### 4. Ordered Gaussian costs

[Ordered](TransportAudit/Ordered.lean) defines the rescaled conditional problem on two standard normals. Feasible functions are integrable, have finite fourth moment and satisfy the section integral constraint almost everywhere. The first component of the displacement is √a times such a function. `Ordered.L₄` is the infimum of the integrated fourth powers. [StrictOrder](TransportAudit/StrictOrder.lean) proves the lower estimate, `Ordered.gap` and strict order for every 0 < a < b. [Endpoints](TransportAudit/Endpoints.lean) proves

```text
L₄(1/6,1) < 3.275 < 3.342 < L₄(1,1/6).
```

The proof integrates the lower inequality and the polynomial and exponential trials, using [Lower](TransportAudit/Lower.lean), [Trial](TransportAudit/Trial.lean) and [Weight](TransportAudit/Weight.lean). The fourth-power infima are checked directly. Realization by one fixed finite law, interpolation between the costs, the other powers and the non-Gaussian extension remain in the manuscript.

### 5. Scalar spectrum

[Atoms](TransportAudit/Atoms.lean) recovers positive masses on an injectively indexed subset of [0,1] from all moments, even with dense support. [Planar](TransportAudit/Planar.lean) proves `Spectrum.rigidity` for two additive subgroups in the plane with no axis points other than zero and summable positive-height energy at parameter one. Equal samples at every positive integer imply equality up to reflection. [Flow](TransportAudit/Flow.lean) and [Period](TransportAudit/Period.lean) prove `Spectrum.periodBound` for a group with two independent integer generators. In the variable u = exp(2t), a multiplicative period r² with r > 1 requires r ≥ (1+√5)/2.

[Packing](TransportAudit/Packing.lean) proves the required summability if |xy| ≥ 1/4 at every nonzero point. [Golden](TransportAudit/Golden.lean) proves `Spectrum.sharpPeriod`, including summability and attainment on the scaled golden-ratio lattice. [ThreePoint](TransportAudit/ThreePoint.lean) verifies positivity and the first four centered moments in Section 20. The finite-sample asymptotic, genericity and the passage between periodic transport observations and lattice dynamics are manuscript arguments.

### 6. Vector cells and changes of reference

[Sharp](TransportAudit/Sharp.lean) proves `Reference.sharpReference` and `Reference.referenceBound`, equations (29a) and (29), for Borel probability measures with finite second moments in a real Hilbert space with the indicated countability and standard Borel assumptions. The hypotheses include the Fréchet derivative and a Lipschitz bound on the gradient. [Wasserstein](TransportAudit/Wasserstein.lean) defines the distance as the infimum over couplings of the square root of the integrated squared distance. [Lifting](TransportAudit/Lifting.lean) constructs the common set of plans by disintegration. The proof uses [Taylor](TransportAudit/Taylor.lean), [Quadratic](TransportAudit/Quadratic.lean), [Infimum](TransportAudit/Infimum.lean) and [Reference](TransportAudit/Reference.lean).

[Range](TransportAudit/Range.lean) proves `Reference.exactRange`. For fixed K, R and b, an error is attainable on the real line if and only if it belongs to the closed interval in (29a). [Pairs](TransportAudit/Pairs.lean) computes distances for the atomic laws, [Hinge](TransportAudit/Hinge.lean) checks the piecewise potential and [Attainment](TransportAudit/Attainment.lean) constructs witnesses. This includes the cases of zero radii and K = 0. The nonlinear torus approximation and asymptotic transfer in Theorems 1 and 2 remain in the paper.

## Scope of verification

Lean checks the formal statements above. The full central limit theorems, estimates on Fourier remainders, sample-size constructions, limiting optimal couplings and priority claims require separate review. The Python diagnostics accompanying the individual papers play no role in the Lean proofs.
