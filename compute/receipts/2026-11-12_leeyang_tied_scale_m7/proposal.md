# leeyang_tied_scale_m7 — proposal (registered 2026-11-12, before any computation)

A rerun, to completion, of the registered `leeyang_tied_scale` (proposal `compute/receipts/2026-11-10_leeyang_tied_scale/proposal.md`,
commit df10a293), which was stopped during `M = 7` (verdict inconclusive). Its question, objects, quantities, hypothesis,
refutation and verdict rule are kept word for word and are not repeated here; read that proposal. This file registers only what
changes and what is added.

## The question (unchanged)
For `M = 1 … 7` and `σ` tied to the zeros (`σγ_M ≤ π < σγ_{M+1}`, three scales `f ∈ {¼, ½, ¾}`), is
`P_{M,σ}(z) = ∏_{j ≤ M} (z² − 2 cos(σγ_j) z + 1)` the diagonal partition function of a ferromagnet on `2M` sites, and does
`W_{M,σ}` approach `Ξ/Ξ(0)` on `|t| ≤ 10`? Sealed door: `RH.ConnectRuelle.rh_of_leeYang_ising_diagonal`.

## What changes (the solver's implementation only; the method's registered parameters are kept)
The old script `compute/sage/leeyang_tied_scale/leeyang_tied_scale.py` cannot be reused unchanged: it writes into the old receipt
(it would overwrite that receipt's `log.txt`, `RUN.md`, `RESULTS.md`), and with scipy's default finite-difference Jacobian and its 12
starts in series on one core it had not finished the first scale of `M = 7` after 1 h 35 min. It is copied to
`compute/sage/leeyang_tied_scale_m7/leeyang_tied_scale_m7.py` with these changes and no others:
1. the receipt folder is this one;
2. `least_squares` is given the exact Jacobian of the residual `log a_k(J) − log a_k`: `∂a_k/∂J_ij = −2 Σ_{|S| = k, S separates i, j}
   e^{−2 cut(S)}` (the function `coeffs_from_J` is unchanged); method, bounds, `xtol = ftol = gtol = 10⁻¹⁵`, `max_nfev = 20000`, 12 starts
   and the seeds `20261110 + 100 M + round(4f)` are unchanged;
3. the 12 starts of a scale run in parallel on at most 4 processes; their starting points are drawn in the same order from the same
   generator as before, and the best start is chosen as before (the first with the smallest residual);
4. rows are written as they complete (`data/rows.jsonl`); `M` runs from `MMIN` to `MMAX` (arguments);
5. a wall-clock budget (argument, seconds) after which the run stops starting new solves and records the unfinished rows.
The old proposal's solver control (a random ferromagnet on 10 sites, seed 7) is kept.

## Runs
* Run A: `M = 1 … 7` (the registered range, so the verdict is computed from this run's rows alone; `M ≤ 6` is recomputed), no budget.
* Run B (reported, no verdict; asked for "if it finishes in under an hour"): `M = 8` (16 sites, 120 couplings, 65,536 subsets), the
  three scales `f ∈ {¼, ½, ¾}` of `(γ_8, γ_9)`, budget 3600 s. Unfinished scales are reported as such.

## Disclosure
Seen before (the old receipt, `M ≤ 6`, every registered scale): every `P_{M,σ}` passes the necessary conditions and is solved to
round-off (residual `≤ 8.9·10⁻¹⁶`, root angles within `1.3·10⁻¹²`, all `J ≥ 0`); the smallest positive coupling falls from `3·10⁻²`
(`M = 1`) to about `10⁻¹⁴` (`M = 5, 6`), one or two couplings exactly 0 in some fits, the largest 0.15–0.36; best `E` per `M`: 0.725,
0.660, 0.600, 0.567, 0.519, 0.502 (`M = 1 … 6`), the fitted ferromagnet's `E_J` equal to it. Not seen: anything at `M ≥ 7`.

## HYPOTHESIS, WHAT WOULD REFUTE IT, verdict rule
Unchanged (the old proposal): H: every `M ≤ 7` has a registered `σ` that passes the necessary conditions and is solved (`r ≤ 10⁻⁸`), and
`E(7) < E(3)`; R1: some `M ≤ 7` fails at every registered `σ` (a necessary condition, or no start reaches `r ≤ 10⁻⁴`); R2: `E(7) ≥ E(3)`.
Positive: H and the solver control passes; negative: R1 and the solver control passes; inconclusive otherwise.

## Controls (added)
* C-J: the exact Jacobian against central finite differences (step `10⁻⁶`) at the solver control's ferromagnet, to relative `10⁻⁵`.
* C-R (reproduction): run A's `σ`, necessary conditions and `E_zeros` at `M ≤ 6` equal the old receipt's rows (`data/rows.json`) to
  relative `10⁻¹²`, and every old solved row is solved again. Either failing makes the verdict inconclusive.

## NODES
RH_ConnectRuelle_rh_of_leeYang_ising_diagonal, RH_ConnectRuelle_rh_of_xiIsLeeYangLimit (context only; no statement edited).
