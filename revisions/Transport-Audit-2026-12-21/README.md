# Transport rates and exact costs

**Revised research collection · 21 December 2026 · Six manuscripts · 147 pages**

These drafts concern Wasserstein distances in central limit problems. They study polynomial rates, limiting constants, projection loss and the effect of microscopic arithmetic structure. This collection preserves the six original releases and supplies revised texts, exact and numerical checks, and a Lean companion.

**Formal status.** Selected results in all six papers are checked in Lean. The full central limit theorems and their asymptotic transfer arguments require independent review. An axiom check concerns the formal statements in the proof files. It cannot certify their correspondence to every assertion in the manuscripts or establish novelty.

[Complete collection](https://github.com/Kohze/mathematics-manuscripts-2026-12-20/releases/download/transport-audit-2026-12-21/Transport-Audit-2026-12-21.zip) · [Lean package](https://github.com/Kohze/mathematics-manuscripts-2026-12-20/releases/download/transport-audit-2026-12-21/TransportAudit-Lean.zip) · [Formal proof guide](https://github.com/Kohze/mathematics-manuscripts-2026-12-20/blob/transport-audit-2026-12-21/revisions/Transport-Audit-2026-12-21/lean/README.md) · [Release checksums](https://github.com/Kohze/mathematics-manuscripts-2026-12-20/releases/download/transport-audit-2026-12-21/SHA256SUMS)

| Manuscript | Pages | Individual archive | Earlier edition |
|---|---:|---|---|
| [Rates and exact transport costs for independent arrays](https://github.com/Kohze/mathematics-manuscripts-2026-12-20/releases/download/transport-audit-2026-12-21/Transport-Arrays.pdf) | 31 | [Source and checks](https://github.com/Kohze/mathematics-manuscripts-2026-12-20/releases/download/transport-audit-2026-12-21/Transport-Arrays.zip) | [Earlier release](https://github.com/Kohze/mathematics-manuscripts-2026-12-20/releases/tag/transport-arrays-2026-12-21) |
| [Projection loss in the finite-support central limit theorem](https://github.com/Kohze/mathematics-manuscripts-2026-12-20/releases/download/transport-audit-2026-12-21/Projection-Loss.pdf) | 21 | [Source and checks](https://github.com/Kohze/mathematics-manuscripts-2026-12-20/releases/download/transport-audit-2026-12-21/Projection-Loss.zip) | [Earlier release](https://github.com/Kohze/mathematics-manuscripts-2026-12-20/releases/tag/projection-loss-2026-12-21) |
| [Typical projection loss and Gaussian limits of optimal transport displacements](https://github.com/Kohze/mathematics-manuscripts-2026-12-20/releases/download/transport-audit-2026-12-21/Typical-Projections.pdf) | 19 | [Source and checks](https://github.com/Kohze/mathematics-manuscripts-2026-12-20/releases/download/transport-audit-2026-12-21/Typical-Projections.zip) | [Earlier release](https://github.com/Kohze/mathematics-manuscripts-2026-12-20/releases/tag/typical-projections-2026-12-21) |
| [Ordered Gaussian costs in the finite-support central limit theorem](https://github.com/Kohze/mathematics-manuscripts-2026-12-20/releases/download/transport-audit-2026-12-21/Ordered-Costs.pdf) | 22 | [Source and checks](https://github.com/Kohze/mathematics-manuscripts-2026-12-20/releases/download/transport-audit-2026-12-21/Ordered-Costs.zip) | [Earlier release](https://github.com/Kohze/mathematics-manuscripts-2026-12-20/releases/tag/ordered-costs-2026-12-21) |
| [Exact scalar transport and the distribution of central limit errors](https://github.com/Kohze/mathematics-manuscripts-2026-12-20/releases/download/transport-audit-2026-12-21/Scalar-Spectrum.pdf) | 28 | [Source and checks](https://github.com/Kohze/mathematics-manuscripts-2026-12-20/releases/download/transport-audit-2026-12-21/Scalar-Spectrum.zip) | [Earlier release](https://github.com/Kohze/mathematics-manuscripts-2026-12-20/releases/tag/scalar-spectrum-2026-12-21) |
| [An exact two-scale formula for finite-support transport costs](https://github.com/Kohze/mathematics-manuscripts-2026-12-20/releases/download/transport-audit-2026-12-21/Vector-Cells.pdf) | 26 | [Source and checks](https://github.com/Kohze/mathematics-manuscripts-2026-12-20/releases/download/transport-audit-2026-12-21/Vector-Cells.zip) | [Earlier release](https://github.com/Kohze/mathematics-manuscripts-2026-12-20/releases/tag/vector-cells-2026-12-21) |

## Main changes and remaining review points

### 1. Independent arrays

Theorem 2 requires bounded tests on all sufficiently large rows before extracting a subsequence. Appendix A gives an explicit symmetric law passing the tests on a sparse sequence while its normalized fourth-power cost diverges there. The proof uses neighboring row scales, so the order of quantifiers matters. The revision also makes the Fourier normalization in (23) explicit and corrects references and derivative estimates.

Lean proves the interpolation and absorption algebra and the exact two-normal quartic calculation behind Section 15. The strict improvement applies to an explicit trial. It does not identify a minimizing field. The low-frequency estimate, the phase recovery, the treatment of lost first moments and the large-observation replacement deserve particular review.

### 2. Projection loss

The revised construction makes the inverse integer coordinate change explicit and gives the dimension-dependent count of frames close to a subspace. The script checks both the 4d and 4d+1 atom models. Lean checks the frame recursion, the kernel obstruction, the slope identity with the given inverse relations, and the half-lattice parity argument. The Fourier comparison and the control of unwanted frequencies in the infinite construction remain analytical steps.

### 3. Typical projections

The paper clarifies the first denominator and uniformity over the parameter net, corrects the section dependencies, and adds a second proof of the small-support obstruction in Appendix A. Lean proves the obstruction once the support contains a chosen standard basis, and checks injectivity in the Fourier representation of the pentagon derivative. The mixing argument and construction of examples attaining the cardinalities remain in the paper.

The existence claims for the two families concern generic choices in the specified charts. They do not cover every law on those numbers of atoms.

### 4. Ordered Gaussian costs

Section 15 gives strict comparison at powers one and four for every unequal pair of positive variances. For 0 < a ≤ b, the proved Gaussian fourth-power gap is

```text
L₄(b,a) − L₄(a,b) ≥ min((b² − a²)/128, ab/40).
```

Lean proves this bound for the infima and the strict inequalities around [3.275, 3.342] at variances 1/6 and 1. This is a certified interior interval. The true two optimal costs are not asserted to be its endpoints. Realization on subsequences of one fixed finite law requires the analytical reduction and the projection papers. The power-one comparison and the extension to general identically distributed inputs are manuscript proofs.

### 5. Scalar spectrum

Theorem 5 proves the interval assertion for limit points under (14) and excludes a singleton at power two. Theorem 6 classifies continuous asymptotically periodic quadratic profiles for categorical three-point laws satisfying (14). The support ratio must be a real quadratic irrational. In the example of Section 20, a transverse reflection halves the previously exhibited period.

Lean proves that the planar quadratic energy samples determine the lattice up to reflection, the obstruction to shorter periods, and sharpness at twice the logarithm of the golden ratio in log n. It checks convergence for the example and the three-point moment identities. Moving from transport observations to the lattice, the full classification, and the statements about typical orbits require the manuscript arguments.

### 6. Vector cells

Section 18 gives the full attainable range of the error in changing the reference by a Lipschitz gradient. Both the upper and lower bounds and every intermediate value in (29a) are achieved already by real laws with at most two atoms each. The independent result in (29a) uses finite second moments, a differentiable potential and a Lipschitz bound on its gradient.

Lean proves the inequality directly for the infima over couplings, the weaker bound (29) and the equivalence between membership in the interval and attainability on the line. It includes disintegration, the derivatives of the piecewise potential and the exact two-point distances. The asymptotic cell construction, physical realization and first-power boundary argument remain separate review questions.

## Reproducing the audit

1. Unpack the complete archive. Run `python verify.py` in the collection directory for file integrity. Add `--papers` to rerun the six companions with NumPy, SciPy, SymPy and mpmath available. Each directory includes its recorded package versions and output. Small floating-point differences may occur on other systems.
2. In `lean`, run `python verify.py --cache --replay` with Elan and Git available. The [Lean guide](https://github.com/Kohze/mathematics-manuscripts-2026-12-20/blob/transport-audit-2026-12-21/revisions/Transport-Audit-2026-12-21/lean/README.md) explains the build and the exact proof scope. The pinned project has 33 proof modules, a root import and an axiom report for 154 named lemmas and theorems. All named results use only the standard axioms `propext`, `Classical.choice` and `Quot.sound`.
3. Each PDF was built with two XeLaTeX passes and checked for page layout, bookmarks and cross-references. Times New Roman is used in the TeX files. Rebuilding can change PDF metadata. The distributed bytes are covered by SHA-256 manifests.

The original manuscripts were checked against their public releases before revision. This edition uses one release tag so that the six papers and their shared proof package can be cited together. All revisions were prepared with OpenAI assistance for independent mathematical review.
