# paired_rows — 2026-12-14

Tom: "compute the paired-rows separation system and then have what are we bringign form levents RH as the peice". This
follows `2026-12-14_multi_tag` and `deep_occupation`. Their product rule separates a product's single phase into one phase
per factor; this run computes the system that does the separating.

**Their system** (paper (r:separatephases), l. 5312–5326; Lemma r:pairrows, l. 5328–5366; "Separating the two phases",
l. 5368–5395).
- **The separation identity.** `−(u − S^a x)(v − S^b yη) + S^{a+b}xyη = −uv + S^a xv + S^b yηu`. Adjoin two rows `u, v`
  with weight `e(−uv) = exp(−πuv)` and translate them: the single phase `e(S^{a+b}xyη)` becomes `e(S^a xv)·e(S^b yηu)`.
- **The paired-rows lemma.** The paired rows alone have finite pressure, and `0 ≤ R_H − R_P ≤ C t^{−1} log(2 + t)`.
- **One copy.** The weight pairs degree `r` of `u` with degree `r` of `v`, with coefficient `(−π)^r/r!`. With `v_p(p) = 1`,
  its valuation is `r/(p−1) − v_p(r!) = s_p(r)/(p−1)`, `s_p` the base-`p` digit sum (Legendre).

**Model.** The rows sit at distance `T` with intercept sum `e₀ = A(0) + B(0) > 0`. Rescaled, the energy per paired degree is
`ε = e₀/t` and `λ = c/t`. A sector is a direct sum of scalar multiples of unit wires between `u` and `v`, so:
- `R_H = −T log(1 − e^{−ε/T})`;
- `R_P = T log Σ_r e^{−εr/T} p^{−λ s_p(r)/((p−1)T)}`.

The local sum factorises exactly over base-`p` digit positions,
`Σ_r x^r y^{s_p(r)} = Π_{j≥0} Σ_{d<p} (x^{p^j} y)^d`. So the gap is a sum over digit positions. Each low position
(`ε p^j/T ≪ 1`) contributes about `λ log p/2` (the mean digit is `(p−1)/2`), and there are about `log_p(tT/e₀)` of them.

Earlier runs of the idea: none on paired rows (searched `compute/INDEX.md` for pair, separation, digit sum, carries).
For Alpöge's side: the quick test `intake/raw/plans_2026-11-20/alpo_skeleton/scratch/lift_vandermonde.py` (Hadamard loss of
Vandermonde rows, `≈ 0.44 N² log N`; scratch, not a receipt).

## Proposal (written before the run)
- QUESTION:
  - (1) Does the separation identity hold as a polynomial identity, and does the exponential factorisation
    `e(−(u − S^a x)(v − S^b yη))·e(S^{a+b}xyη) = e(−uv)·e(S^a xv)·e(S^b yηu)` hold coefficientwise in formal power series
    with `π` an indeterminate?
  - (2) For the paired rows, is the exact gap `R_H − R_P` nonnegative, and does `t·(R_H − R_P)/log t` tend to `c/2` as
    `t → ∞` (`p ∈ {2, 3, 5, 7, 1009}`, `e₀ ∈ {0.5, 1, 2}`, `T = 1`, `c = 1`, `t = 1 … 10¹²`)? That is their lemma's
    `O(t^{−1} log t)` with the constant `C = c/2`.
  - (3) For comparison on Alpöge's side, his near-orthogonality condition (`LinkS`, the Hadamard gap
    `log Π‖row_i‖ − log|det|` at the archimedean place). What is it for the exactly orthogonal integer rows of the record's
    code chain (`RH.CodeHodge.codeMat m`, the `±1` character table of `(ℤ/2)^m`), with their depth `v_2(det)`, and for
    Vandermonde rows?
- HYPOTHESIS:
  - (1) Both hold.
  - (2) The gap is `≥ 0` everywhere, and `t·gap/log t → c/2 = 0.5` for every `p` and `e₀`, the constant set by the mean
    base-`p` digit.
  - (3) `codeMat m` has Hadamard gap exactly 0 and `v_2(det) = m 2^{m−1}`: perfect orthogonality, with all its depth at
    the place 2. Vandermonde rows have gap `≈ 0.44 N² log N`, as in the quick test.
- REFUTES: (1) any coefficient where the factorisation fails; (2) a negative gap (would contradict the lemma's
  `0 ≤ R_H − R_P`: a stop), or `t·gap/log t` not settling, or settling away from `c/2`; (3) a nonzero gap for `codeMat`.
- NODES: (none)

## Run
- command: `sage compute/sage/paired_rows/paired_rows.sage > compute/receipts/2026-12-14_paired_rows/log.txt 2>&1`
  (under `/usr/bin/time -l`)
- SageMath 10.9 (2026-05-04), Darwin arm64; git commit at the run `d6e9961a6e6897558fb436651c27bb4b596b2b04`
- wall time 4.0 s; peak resident memory 0.29 GB
- parameters:
  - (1) `(a, b) ∈ {(1,1), (1,2), (2,3), (3,1)}`; factorisation through total degree 9 at `(1,1), (1,2)`;
  - (2) `p ∈ {2, 3, 5, 7, 1009}`, `e₀ ∈ {0.5, 1, 2}`, `T = 1`, `c = 1`, `t = 10^{0, 2, …, 12}`, 250 bits, digit product
    to `x^{p^j} < 10⁻⁷⁰`;
  - (3) `codeMat m`, `m = 1…6`; Vandermonde `N = 5, 10, 20, 40, 80`
- log: `log.txt`
