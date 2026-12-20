# Review notes for version 3

This record describes internal adversarial checks, including independent AI review passes. It is not a report of external peer review or certification of priority.

## Tail bounds

- The exponent in the independent-sum inequality must retain the Gaussian factor 1/2. Using the exponential parameter capped at six times the logarithmic cutoff leaves a squared polynomial error. Integration at the moment endpoint then avoids a logarithmic loss.
- The weighted color argument with fixed slack proves an order bound. Lemma 4 separately recovers coefficient one by counting rare events within each independent set. It uses no independence between colors.
- In the third-moment extension the weight cancels the set size for the cubic input. The estimate controls a positive excess over a threshold. It does not bound the full cubic mass of all blocks that cross that threshold by e.

## Fourier and cell arguments

- Equation (12) includes the subtraction of the squared characteristic-function deviations. Its first two derivatives are negligible because the maximal block variance is little-oh of the squared error scale. A limiting variance atom at zero removes all nonzero resonances.
- A counterexample on page 5 shows how first moments escape at p = 3. The proof tracks the truncated cubic budget independently of weak convergence. The finite checks use square values of k so all example parameters are rational.
- The proof of Lemma 10 explicitly assumes a shrinking scale. A grid approximation on cells does not hold as stated without that hypothesis. For the aligned marks in Proposition 11 the mark variance can exceed the error scale. All factors are compared to Gaussians of matching variances before Fourier inversion.

## Extremal construction

- The conditional main-side distributions use split atoms. A random permutation restores identical marginal laws, and lifting the sums restores each entire product distribution. No joint product law across sides is required.
- The outlier pair has the correct expected number of slots. Rational enumeration checks all quantile intervals in 27 finite models and reconstructs the exact original marginal including outliers. The discrete rotation tests separately check both endpoints and difference counts. These tests do not certify the continuous Gaussian kernel.
- The four Gaussian coordinates for the correction are sampled conditional on the desired sum. Their specified Gaussian distributions are unconditional. Sampling independent Gaussian coordinates in their place would destroy the exact grid.
- In Proposition 11 an integer number of spacings defines each mark size throughout the variance adjustment. This avoids presupposing a spacing before the Bernoulli parameter is chosen.

## Unequal sides in version 2

- The aligned construction uses a fixed integer multiple of the spacing. The mark variance tends to a positive constant here. Retuning the background variance uses a different parameter interval from the small-mark construction of Section 8.
- In the two-group construction one approaches the largest positive root from below while keeping the jump size strictly positive. The full moment constraint includes the extra variance factor before scaling down.
- The singleton removes the centered excess count exactly. Convexity controls its moment without independence across sides, using the unconditional binomial tail on each side. The Gaussian correction handles the residual error of the capped counts.
- Rational examples test both contact values, the strict comparisons and the derivative sign. These checks cover selected parameter values only. They are separate from the proof for real p in the paper.

## Comparable scales in version 3

- The side budget is uniform after normalization by the square root of one plus the relative length. An additive error proportional only to length can fail on very long sides. The change of weights absorbs the larger error. For vanishing component fractions the Gaussian exponent retains the reciprocal component fraction before the measure is rescaled.
- At zero limiting span, the assigned level is at most the available contribution after reweighting. The floor is taken before division by the common cost factor. The separate sign profile restores the missing variance without needing a grid.
- Cubic mass escaping beyond the aggregate cutoff uses only unused charged capacity. Uncharged contributions are bounded after averaging across sides. This order of operations permits simultaneous hits on arbitrary sets of sides.
- The ordinary multipartite construction splits each state and side type once. A cyclic array realizes the same column mean at every copy and the same cost on each copy of a type. Zero free entries use symmetric mass from the sign law. A singleton absorbs the centered clipping excess and Gaussian sides repair the bounded error. The common spacing uses the number of main sides after reservations.
- Splitting a common Poisson count among positions on every side preserves the product law within each side. All occurrences are counted in the total displacement. Independent superposition avoids a covariance error.
- The approximation bound transfers cubic mass from deleted states to the residual budget only for p = 3. If the enlarged residual is zero there is no replacement to make. At positive span, renormalization also changes the span, and the error bound includes that change.
- The clique threshold proof uses the strict cutoff x > t_+. Equality belongs to the lower levels. The estimate from Minkowski bounds the moment on the upper levels because their root strictly exceeds the other branch of the maximum. The case of no upper levels is treated separately.

## Limits

The fifteen Lean declarations check the steps described in Section 15. The formal file does not encode the principal limit theorems or all of Theorem 16. The threshold is defined implicitly. Fixed color budgets, higher-dimensional transport and graph-specific attainment lie outside the proved assertions. The literature comparison is targeted and cannot exclude an earlier equivalent result.
