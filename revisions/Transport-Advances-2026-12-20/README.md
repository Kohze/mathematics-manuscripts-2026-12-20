# Two transport manuscripts | Revised research drafts

20 December 2026

These two revisions extend the versions in [the original private archive](https://github.com/Kohze/mathematics-manuscripts-2026-12-20/releases/tag/v1.0.0). Both retain the original proofs and introduce new sections. The results are proposed mathematical arguments awaiting independent review. The computations check examples and formulas. They do not certify the proofs, priority, or general limit theorems.

## 1. Sharp fourth-moment constants

[PDF, 28 pages](01-Sharp-Fourth-Moments/Sharp-Fourth-Moments.pdf) · [LaTeX](01-Sharp-Fourth-Moments/Sharp-Fourth-Moments.tex) · [Checks](01-Sharp-Fourth-Moments/checks.txt)

Read Section 11 on pages 23–27. For independent scalar summands with total variance one, write s² for the sum of fourth moments. The expansion in (11.1) separates the skewness, the Fourier integral away from zero and a Gaussian mixture formed from the individual tails. The proposed uniform error is O(s³). No moving lattice needs to be selected.

**Where improvement fails.** On two interlaced grids, the normalized transport correction tends to 1/4 and the Fourier correction tends to 1/8. The difference of the original costs divided by s³ tends to 1/(16√2). This rules out a uniform little-oh remainder for these same three terms. It leaves open refinements with additional terms. At k = 76 the independent numerical calculation gives 0.250030 and 0.125019. Omitting the mixture is also unsafe, as shown by the rare-jump lower bound on page 24.

**Referee priorities.** Check the mixed second difference of the normal quantile functional at the two extreme tails, the use of the even part of the tilted Fourier product, and the inversion of the two conditional binomial distribution functions. The new scalar argument uses the earlier fourth-moment estimate and Gaussian comparison lemma. It does not improve the dimension dependence of the multivariate estimate.

## 2. Polynomial rates and exact costs

[PDF, 52 pages](02-Independent/Exact-Transport-CLT.pdf) · [LaTeX](02-Independent/Exact-Transport-CLT.tex) · [Checks](02-Independent/checks.txt)

Read Sections 18–19 on pages 45–50. The converse in Theorem 16 treats every finite order q > 1 in fixed dimension with identity covariance when the central cost is fixed by the first-scale or strict-frequency hypothesis. In the scalar quadratic case, the inverse formula also allows a moving arithmetic term. The curve criterion then specifies which bounded uniformly continuous profiles can arise in a family with fixed first four moments.

**Where improvement fails.** In the golden-ratio family, the proposed attainable constant limits of n²W₂² form a closed ray starting between 0.12493185 and 0.12493189. The value 0.1245 exceeds every arithmetic value but fails the survival-function constraint. The value 0.125 is attainable by cancellation. This is a different law from the bounded two-sign example in the earlier sections. The inverse stability estimate has exponent 1/(q+1) for the tail convolution. A family of oscillating tails rules out every larger exponent under the same hypotheses. A finite-sample error bound also requires control of the approximation to the convolution.

**Referee priorities.** Check the original compact-group recovery argument as an input to the new results. Then check the real-frequency proxy in (58)–(59), the passage from distributional positivity to a decreasing survival function, and the rounding and moment completion in the example. The attainable range applies to the stated family. It is not a universal bound over scalar laws.

## Reproduction

Run XeLaTeX twice on each source in its own directory. The documents use Times New Roman and newtxmath. Run the scripts below with Python and NumPy, SciPy, SymPy and python-flint. The recorded checks used Python with optimization disabled, so assertions are active.

- In 01-Sharp-Fourth-Moments run `python -B verify.py` and `python -B interlaced.py`. The latter compares sorted binomial quantiles with a separate sum over reciprocal peaks, and checks a rare mixture by quadrature.
- In 02-Independent run `python -B verify.py`, `python -B golden.py`, `python -B cancellation.py` and `python -B profiles.py`. The cancellation script imports the interval calculation in golden.py. The profile script uses a rounded two-harmonic approximation for numerical tests of the inverse and the tail integral. Those tests are separate from the rigorous interval bounds on the threshold expression.
- The Formal directory is the unchanged companion to the original fourth-moment paper. Its Lean transcript concerns earlier finite identities. Lean was not rerun and does not cover the new arguments.
- Run `sha256sum -c SHA256SUMS` from the directory containing this file to verify the extracted snapshot.

Both revisions were developed with OpenAI assistance. Original byline status is unchanged.
