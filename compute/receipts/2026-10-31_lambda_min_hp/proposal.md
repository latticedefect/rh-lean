# lambda_min_hp — proposal (registered 2026-10-31, before any computation)

Pasted plan (2026-10-31): "λ_min sitting at the float floor means double precision has run out, not that the inequality is
tight. Recompute λ_min in 50- and 100-digit arithmetic for several x, and fit how it falls with x."
Already on record (pontryagin_index, 60 digits, 16-function cosine span, ζ's window form with the pole in): λ₂..λ₄ resolved
and positive (e.g. N = 46: 7.5e−34, 5.4e−29, 6.9e−25), a geometric ladder; λ₁ below the quadrature deviation (≈ 2e−38).

## Method
The record's script `mp_window.py` (copied unchanged to `compute/sage/lambda_min_hp/`, only its output directory made
configurable through OUTDIR), at MPDPS = 50 and 100, levels N = 20, 46, 100. Two quadrature levels (coarse, fine) as in the
script; the fine–coarse deviation is the error bar. Reported per (N, dps): the lowest four eigenvalues of `W_zeta (pole in)`
and the deviation; λ₁ counts as resolved when it exceeds 10× the deviation.

## Registered predictions
If λ₁ is resolved at 100 digits: positive and exponentially small; fit log λ₁ against log N. Verdict: POS if λ₁ > 10·dev and
> 0 at every N at 100 digits; NEG if any resolved eigenvalue is negative; MIXED if λ₁ stays unresolved at 100 digits (then the
quadrature, not the precision, is the floor). Cap 3 h wall clock, background.
