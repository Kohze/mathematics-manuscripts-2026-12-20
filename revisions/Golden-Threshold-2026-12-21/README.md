# The golden-ratio threshold

These two research notes concern Section 19 of the [revised transport manuscript](../Transport-Advances-2026-12-20/02-Independent/Exact-Transport-CLT.pdf). They are drafts for independent review.

1. [Threshold calculation](Golden-Threshold.pdf) evaluates equation (65) and checks rational approximations. [LaTeX source](Golden-Threshold.tex)
2. [Scalar proof audit](Threshold-Audit.pdf) explains why the quotient gives a logarithmic average below the minimum for the family in equation (61). It also derives the scalar transport expansion used in the audit. [LaTeX source](Threshold-Audit.tex)

## Reproduce the calculations

Use Python with python-flint 0.9.0 and SymPy. Keep assertions enabled.

```sh
python -B relations.py
python -B direct.py
```

The first command imports `certify.py`. Compare the outputs with [results.txt](results.txt) and [direct-results.txt](direct-results.txt), respectively. The checksums in `SHA256SUMS` cover the nine files in the accompanying ZIP apart from the checksum file itself.
