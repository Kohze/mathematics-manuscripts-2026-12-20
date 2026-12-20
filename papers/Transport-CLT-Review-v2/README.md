# Wasserstein central limit project

## Recovery checkpoint · 20 December 2026, 20:45 UTC

The six manuscripts are research drafts. A first complete version of the finite-sample simplex proof is included. Nothing here has been independently refereed or submitted. The manuscripts resulted from mathematical work with OpenAI assistance. Author names and a priority assessment are pending.

The editable copy is in `output/pdf/Transport-CLT-Review-v2` relative to the project root. The archive is a time-stamped snapshot, so subsequent edits to the working copy will leave it unchanged. The earlier two-paper review and the four earlier scalar papers remain in their original folders.

## Reading order

1. **Sharp fourth-moment constants**, 23 pages. The main question is the uniform small-moment limit of squared quadratic Wasserstein distance for isotropic independent arrays in fixed dimension. The proposed optima are 1/3 and (5d+7)/(36d) in the general and identically distributed cases. The latter is achieved by the uniform regular simplex. Includes arithmetic profiles and stability.
2. **Polynomial rates and exact costs**, 46 pages. Rates and subsequence profiles in the independent identically distributed case. Covers Gaussian and Edgeworth comparisons, tail conditions, characteristic-function peaks, a scalar formula and a golden-ratio example.
3. **Vector transport on colored graphs**, 33 pages. Includes the square as planar optimizer, a two-coordinate transition and a proposed uniqueness proof for the cube for all sufficiently large fixed dimensions. The second correction in Theorem 5 is 0.22585469677 divided by the square root of the dimension. The threshold dimension is not specified.
4. **Excursion costs**, 25 pages. The moment range from three upwards. Includes the proposed complete scalar curve, the change at the fourth moment and the high-dimensional limits. Read alongside paper 3.
5. **Lattice corrections**, 25 pages. Terms of order 1/n, 1/n² and 1/n^(5/2) for the squared quadratic transport cost. Rectangular Delaunay faces can contribute the last term.
6. **Exact simplex**, 42 pages. Start with `06-Exact-Simplex/Exact-Simplex.pdf`. The proposed theorem gives the uniform regular simplex as the unique maximizer for every sufficiently large sample size in the small-moment regime. This is stronger than the limiting assertion in paper 1. It depends on papers 1 and 5. The proof plan in that directory is an earlier working note. The manuscript supersedes it.

## Reopening the work

Each of the six numbered folders includes the PDF, editable XeLaTeX source, Python checks and recorded output. Run XeLaTeX twice on each source. The style uses Times New Roman and newtxmath. Run the Python files in their own folders. The scripts use standard Python or the packages imported at the top of each file, including SymPy, mpmath and python-flint. The Formal folder records a separate Lean check of 18 finite algebra and geometry statements for paper 1. The proof of the limit theorems requires analysis beyond those checks.

The priority is to audit the moving-cell derivative estimates and noisy-label coupling in paper 6, then audit the analytic proofs and numerical certificates in papers 1 through 5. Treat all claims as provisional until that work and independent review are complete. A quality target is a research aim, with no outside rating implied.

The archive includes SHA256SUMS listing the byte digests of the files. A separate .zip.sha256 gives the archive digest.

