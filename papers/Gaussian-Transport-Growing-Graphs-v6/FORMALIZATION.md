# Formalization guide for revision 6

Read Sections 3 and 5 and Appendices A to D of the manuscript alongside this file. The theorem count is for the twenty-nine local Lean modules combined. No numerical experiment enters the Lean proofs. Run check.py as described in README.md for a clean build and per-module kernel replay.

## Local probability and expansion

LocalDeletion.remove uses the hypothesis Separated for pairs of disjoint families, plus reflexivity of closed neighborhoods. The local observable is a measurable complex-valued function of a family. Each phase is a measurable function of a vertex value. The outside sum is obtained by subtracting the neighborhood sum. The lemma gives independence from this difference.

LocalDeletion.deletion proves equation (8) on a measure space, assuming independence from the outside test and the indicated integrability. LocalDeletion.expansion assumes independence from the outside phase. It proves a single finite expansion of the exponential with the exact residual at arbitrary order. LocalDeletion.next_term checks the sign of the extracted term. GraphWords.lean uses these results as inputs to the exact recursion.

Kernel.Graph takes a joint measurable family with values in a compact second-countable Borel space. The phases and local observable are continuous. Use a closed ball of clipped values, with the frequency fixed. Kernel.step proves the observable expansion, invoking independence after deletion. Kernel.split_power expands neighborhood powers over ordered words. Kernel.child_support verifies the support size and neighborhood condition. Kernel.collect recurses with degree budget n reduced by the word length. Kernel.recursive and Kernel.row_expansion retain the mean terms and all residuals. The proof uses the deterministic mean in each child, so labels for fresh copies do not enter this exact identity. The support radius in revision 4 treats centering directly for the absolute error as well.

## Deterministic scales

LocalShell permits any strictly positive scales that increase at least twofold. The dyadic instance uses powers of two. Position sets index factors and can represent repetitions by using different positions with equal values.

- large, crossing, crossing_sum and small check the alternative factorwise estimates from the earlier proof. Revision 5 only needs the geometric head and tail bounds for the integer extraction. Equation numbers (9) and (10) now refer to the support cutoff.
- fractional bounds the minimum of two normalized Taylor powers over finite scale sets. The constants depend on the fractional part of the exponent.

## Taylor and moment estimates

ShellTaylor.Regular is an explicit hypothesis on a curve in a real normed space on the unit interval. The bound required for derivative j is C times t to power j. ShellTaylor.high and low derive the two Taylor estimates at the endpoint. The low estimate uses the estimate at the previous order and the explicit last term, with a separate order-zero case.

ShellMoment.fractional_series combines the Taylor theorem with the sum over scales, the mixed product estimate and the neighborhood power-mean estimate. It returns summability and an infinite-series bound. Here n < r < n+1, p = card I + r, A = sum of the marks on J divided by D, and card J ≤ K D. At a fixed outcome one sets t equal to scale times A, after normalizing the degree k−1 multiplier by its scale power. FourierRemainder.lean now supplies this regularity for an actual inverse Fourier kernel in normalized coordinates.

## Analytic bridge in Appendix A

The new results share the namespace Kernel. The weight is incorporated into the function before taking the L1 norm. The exponent M is a natural number. One can increase a fixed real moment order to an integer for estimates in the paper.

- derivative_L1 proves differentiability of a curve of L1 classes by dominated convergence of the norms of the slope errors.
- pointwise and majorant use high-order Schwartz seminorms, polynomial weights and a locally integrable bound uniform in the differentiating parameter. This bound can depend on the scale. row_norm integrates after translation to get the scale-uniform estimate.
- curve_hasDeriv, iterates and smooth supply strong derivatives of every order. normalized supplies ShellTaylor.Regular with an explicit cost independent of scale for a fixed profile, base point, shift bound and derivative order.
- rescale and normalized_coe identify the rescaled inverse Fourier transform with the weighted curve almost everywhere. The convention for Mathlib is positive inverse phase with a factor 2π. Appendix A writes out the reflection of the paper's frequency and the monomial scaling separately.
- inverse_jet, rem_zero, rem_succ and remainder_coe identify the normed-space Taylor residual with the inverse transform of minus LocalDeletion.remainder evaluated at the negative phase. The sign is forced by endpoint minus Taylor polynomial. residual_norm states the resulting equality of the norm and a weighted integral.
- explicit_series uses this identification and ShellMoment.fractional_series to prove a summed bound for an actual Schwartz profile. There is no derivative hypothesis on the curve in this theorem.
- UniformEstimate.lean supplies one sequence for a family of kernels with a common cost cap. uniform_bound is pointwise at a chosen scale, while uniform_sum proves summability and a moment estimate for the same majorant. The statements permit a different admissible profile or shift at every scale. The characterization of cutoff families by finitely many frequency derivatives remains in the paper.

## Graph and transport

TreeCharge uses a nonnegative symmetric neighborhood matrix with vertex weights satisfying a row budget. Set the matrix to closed adjacency and every weight to 1/D. The root, old and new theorems check the starting condition and each successive extension by a child. aggregate converts a per-assignment sum of position charges into a vertex sum. large_aggregate and small_aggregate give composed special cases with a common vertex-mark function. This gives an alternative position count. The new proof in TreeBudget uses the full set of ordered words directly.

StoppedPath.stopped verifies (16) for a deterministic terminal index, all nonnegative increments and all positive real q. Coupling path measures and averaging over stopping events remain mathematical arguments in the paper.

## Recursive bound, equation (22)

The public statements are Kernel.row_series and Kernel.kernel_series in RowSeries.lean. Follow their dependencies in this order.

1. SupportMoments.lean uses arbitrary continuous nonnegative marks on the state space. loadAt is the sum of observed powers over the support plus its expectation. radius is its p-th root. Controlled means an observable is bounded pointwise by C times the k-th power of this radius. centering uses Jensen to pay a factor three. child_control propagates the estimate for an ordered word of length j+1, with coefficient 3 C / D^(j+1) for phases bounded by mark / D.
2. WeightedExpectation.lean defines Shield. A continuous weight and its continuous majorants off each vertex neighborhood have mean at most L. polynomial_shield constructs them when every neighborhood sum has norm at most b. At b=2 the constant is 5^M times the mean weight. weighted_vertex uses the actual separation hypothesis.
3. NodeBound.lean estimates the finite sum of normalized costs at one node when the remaining order r lies strictly between n and n+1. The factor 6 combines centering with the two Taylor bounds. No claim is made at the integer endpoints.
4. GraphMass.lean and WordsCost.lean bound the transfer of charges to ordered children. The spread operator is identity plus closed adjacency divided by D. total_spread uses symmetry. word_budget counts every position in every word including repetitions and is valid for overlapping neighborhoods.
5. TreeBudget.lean defines treeExpense on the same child observables and words as collect, with the remaining degree reduced by the word length. It sums positive bounds and includes the internal nodes. tree_budget is the strong induction. row_budget sums singleton roots. The coefficients in Appendix B use j for the word length, corresponding to j.val+1 in Lean.
6. RowSeries.lean proves additivity over finite scale sets and passes to infinite sums. For kernel_series, the supplied cost v is almost everywhere strongly measurable in the random outcome at every node and scale. FitsKernel requires pointwise domination by the weighted normalized inverse Fourier residual for some Schwartz profile and shifts with cost at most c times the weight. The profile need not be the same across scales. cost_bounds invokes uniform_bound and proves integrability of the weighted product by domination, before applying integral comparison. Both tree recursions use the fixed graph phases. The Fourier profiles are external inputs. To use the result for a particular row, choose a unit direction for those phases and the associated interpolation polynomial for the profile.

The proof checks this implication for all admissible data. It does not assert that a characteristic-function residual at arbitrary frequency is identical to one fixed-direction observable.

## Integer orders, equations (9), (10) and (23)

Previously the integer proof replaced the neighborhood shift by one restricted letter by letter. Revision 5 keeps the original shift throughout. In the formal code m is n+1. The old observable has degree k+1 in the estimates named main_sum, last_sum, terminal_sum and edge_tree_budget. Thus the paper's k equals k+1 in those Lean binders. The positive degree is used explicitly.

1. EndpointGate.lean defines gate. gate_head and gate_tail prove (9). edge_sum proves (10), and edge_kernel applies the inverse transform bound at both adjacent Taylor orders with the same divisor. The factor two outside edgeBound is a harmless relaxation.
2. EndpointExtraction.lean constructs lastWord as a continuous observable using only the support of the child. local_eq checks that the radius computed on the old coordinates agrees with the full-state radius. extraction splits the exact integrated remainder into the blend of adjacent remainders, the extracted means times the characteristic function, and the final order-zero errors. The last deletion uses the established graph separation theorem.
3. EndpointCenter.lean proves center_list by Jensen and the triangle inequality for finite sums of absolute values. child_refined keeps the parent radius separate from the radius of the child. last_sum pays for the scale factor with one old power and charges only p-1 powers to the child. It includes the subtracted mean.
4. EndpointCharge.lean proves the generic weighted estimate for 6 C times the sum of two p-th powers. EndpointPayment.lean supplies main_sum and terminal_sum, with multiples 10 and 7 respectively. The second includes a single coefficient charge at index zero. EndpointLocal.lean combines the estimates over all final words.
5. IntegerSeries.lean defines the accumulated cost in edgeTree. integer_series proves summability and the bound in (23) for the majorant with n+2=p. The hypotheses include graph separation, degree, symmetry, an admissible weight, phase domination and singleton roots. It does not impose a moment bound on the size of the whole graph. The right side displays the sum of expected p-th powers explicitly.
6. IntegerExpansion.lean proves integer_expansion for a fixed phase family. The old collected means stay unchanged. The extra polynomial contributes the sum of accumulate applied to extra. The residual uses accumulate applied to rest. row_extra_le bounds the modulus of the new coefficient at any scale by the first entry of the majorant, assuming the weight and scales are at least one.
7. IntegerKernel.lean defines EndpointFit for real costs. Its measurable integrands are bounded by normalized Fourier costs for the two adjacent orders and the final deletion. fit_le establishes the integral comparison including integrability. integer_kernel_series sums these costs. For nonnegative costs the absolute value outside each accumulated tree is redundant. Costs at unused nodes can be taken to be zero, using the zero Schwartz profile. The coefficient is bounded by the separate theorem row_extra_le.

## Interpolation and uniform coefficients, equation (24)

Sampling.lean uses the complex span of real-linear coordinate monomials. For each degree j, interpolation constructs at most d^j sites in the closed unit ball. The sites and weights are independent of the graph. The induction extends a partial interpolation operator by one normalized residual. The proof does not divide by the frequency norm.

FormAlgebra.lean proves closure under adjoining linear factors and finite products. integral_form moves a finite interpolation formula through the integral. evaluated_form includes evaluation at any real multiple of a frequency.

GraphForms.lean uses a family of observables with common support and a varying phase on a fixed graph. word_form and last_form apply the degree rule to the existing child and lastWord definitions. top_form proves homogeneity for accumulate applied to extra. low_form places the full ordinary sum of means in a sum of homogeneous subspaces. No differentiation of a characteristic function is needed to classify these polynomials.

DirectionalRow.lean specializes to the imaginary inner product with a vertex vector in a real inner product space with a finite basis. node_interpolation applies to the centered parent and the centered last word. row_top_bound invokes integer_series and row_extra_le on the unit ball. row_coefficients fixes the coefficient constant before quantifying over the graph, marks, continuous vertices, roots and scale. The statement concerns one component at a time, in an ordered monomial representation. It gives the coefficient estimate once the scale weight, degree and marked moment budget have been supplied.

## Remaining formal obligations

1. Construct the actual cutoff profiles and uniform seminorm bounds and apply the normalization and Fubini to the random coefficients. This connects (22) and (23) to the specific residual in (6). The graph identities, polynomial interpolation and estimates for admissible kernels are verified separately.
2. Identify the lower collected means with the Taylor polynomial of the log characteristic function and assemble the vector-valued statement of Lemma 4.
3. The subsequent Fourier argument, positive density flow, probability coupling, and extremal analysis remain outside the formal proof. The full central limit theorem has not been verified by Lean.
