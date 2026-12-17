# wilson_hecke — 2026-12-16

Tom, 2026-12-16: "Add it" (Seth Schultz's note on receipt `2026-12-14_hecke_angle_law`: after matching spin ½, for every
positive coupling and every integer `k ≥ 2`, `0 < W_k < H_k < W₁^k`, with `W_k = decayRatio k β` the one-link Wilson ratio
and `H_k = (k + 1)/B_k(η)` the Hecke edge ratio, `r1 β = sech η`; and the exact `η⁴` coefficient the earlier receipt fitted).

The Lean is `Vendor/Whole/Dec16/WilsonHecke/WilsonHecke.lean` (`RH.WilsonHecke`): the half `H_k < W₁^k` is proved
(`edge_lt_decayRatio_one_pow`, `edge_lt_wilson_one_pow`, through the step `H_{n+1}/H_n ≤ sech η`, `heckeEdge_succ_le`);
the half `0 < W_k < H_k` is stated, not proved (`WilsonBelowEdge`). This run checks both halves numerically and derives the
`η⁴` coefficient. Seth's own proof and checks (a PDF and a source zip) were not available here; this check is independent.

Disclosure: an exploratory run of the same grid check (k = 2..60, `β` = 10⁻⁴..10⁴, 50 digits) and of the `η⁴` coefficient
for k = 2..7 was done earlier today in a scratch folder, before this proposal was written. Its outcome was: no failure,
and the coefficient `−k(k + 2)(k − 1)(k + 3)/180` at k = 2..7 and for symbolic `k`. The proposal below is therefore a
record of what is checked, not a blind prediction.

## Proposal
- QUESTION: (a) Over `β = 10^{e/20}`, `e = −80..80`, and `k = 2..60`, with `η = arcosh(1/W₁(β))`, does
  `0 < W_k < H_k < W₁^k` hold? (b) Do the step forms hold: `W_k/W_{k−1} < H_k/H_{k−1}` (k ≥ 2, not in Lean) and
  `H_k/H_{k−1} < W₁` (k ≥ 2, `heckeEdge_succ_lt`)? (c) What is the `η⁴` coefficient of `W_k − H_k` as `β → ∞`, from the
  asymptotic series of `I_ν(x)`, `x = 2β`? (d) At `q = 2, 3, 5, 7` and `k = 1..6`, are `W_k(β*(q))` and `H_k` those of
  receipt `2026-12-14_hecke_angle_law`?
- HYPOTHESIS: (a), (b) hold at every grid point; (c) the coefficient is `−k(k + 2)(k − 1)(k + 3)/180` for every `k`;
  (d) agreement to 6 decimals.
- REFUTES: any grid point with `W_k ≤ 0`, `W_k ≥ H_k`, or a step form failing; a coefficient other than the formula.
  Stop (a Lean statement contradicted): `H_k ≥ W₁^k` at some grid point with k ≥ 2; `B_k(η) sinh η ≠ sinh((k + 1)η)`
  beyond 1e−40 (`boostChar_mul_sinh`); `(k + 1) coshᵏ η > B_k(η)` (`boostChar_ge_pow`).
- NODES: (none)

## Run
- command: `sage -python -I compute/sage/wilson_hecke/wilson_hecke.py > compute/receipts/2026-12-16_wilson_hecke/log.txt`
- python: Sage's Python with mpmath and sympy; `/usr/bin/python3` has no mpmath
- parameters: mpmath at 50 digits; `W_k = I_{k+1}(2β)/I₁(2β)` (the classical value of the tree's `decayRatio k β`);
  `β*(q)` by 200 bisection steps on `W₁(β) = sech η`; the `η⁴` coefficient by sympy on the first five terms of the
  asymptotic series of `I_ν` (formal: the series is asymptotic, not convergent)
- machine: Darwin arm64
- repo commit: 4ed8390cffa6084d2aedd0e9635fd40469f6939f (script, Lean module and this file uncommitted at the run)
- wall time: 9.6 s
- log: log.txt. The script was run twice. The first run flagged q = 7, k = 6 in (d) as a mismatch: it compared 6
  significant digits (0.00445134) with the earlier table's 6 decimals (0.004451). The comparison was changed to
  `|Δ| < 5e−7` and the label of the `W_pos` line clarified (it prints the smallest `W_k`, not a margin); every other line
  of the output is identical between the runs.
