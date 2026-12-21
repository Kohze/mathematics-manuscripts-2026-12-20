# Projection loss in the finite-support central limit theorem

A research draft for independent review, 21 December 2026.

The question concerns one sample size. It differs from recovery of a bound that is known to hold along the whole sequence. The proposed upper factor is the square root of one plus the number of logarithms needed to get from n to at most one. A fixed symmetric law is constructed that requires the order of this factor on a subsequence.

## Reading routes

- The main statements and notation are on pages 2-3.
- Pages 4-5 count the relevant frequencies. The volume lower bound applies to each sublattice even if the full lattice has large covolume.
- Pages 6-11 prove the transport comparison, including the first-power lower bound, the quadratic equivalent in the amplification regime and an estimate for every orthogonal projection.
- Pages 12-18 construct a single fixed law with 4d+1 atoms. The sample sizes are nested towers. The matrix at infinity is fixed before sampling.
- Page 19 gives the even rounding construction with 4d atoms, including the additional half-integer frequencies, and an obstruction at support size at most 2d.
- Pages 20-21 give the relation to the previous work and a verification guide.

The dimension, the finite law and the transport power are fixed in the main comparison. The stated quantitative constants are not uniform over growing support sizes. The lower bound is asymptotic. The earlier uniform rate theorem is not a premise in these proofs.

## Revised proof details

The proof of (19) gives the inverse integer coordinate change explicitly. A k-dimensional subspace can be close to principal directions from at most k distinct frames at the threshold in Section 17. The accompanying Lean module `TransportAudit.Frames` proves integer spanning and pairing under arbitrary symmetric updates, the kernel characterization and coordinate gap in (19), the slope increment given inverse relations, and the obstruction for half-lattice points under even rounding. The Fourier comparison, orientation construction and asymptotic estimates are informal.

## Reproduction

Run `python -B verify.py` with assertions enabled. Check versions and outputs against `checks.txt`. Exact integer arithmetic tests the frame identities, including the even rounding parity. A separate 180-digit single-frame calculation uses the original walk probabilities. It tests the normalization of the principal energy for both the 4d+1 and 4d atom versions. The small reflection experiment checks volumes of finite collections of directions. These computations cannot verify the asymptotic construction or the analytic transport arguments.

Build the PDF with two passes of `xelatex -interaction=nonstopmode -halt-on-error Projection-Loss.tex` with Times New Roman installed. Checksums cover the original files. PDF metadata can change on rebuilding.

Prepared with OpenAI assistance. Proofs and priority await independent review.
