# breathing_ladder_2 — proposal (registered 2026-11-12, before any computation)

Tom: "its right its a mistake you mad or percrission", "the first few primes are tough because it hasn't smoothed out yet",
"it jumps to the next after 12", "why mod 12 is everwhere", "write it down in detail chase it". The idea and its details:
`intake/raw/plans_2026-11-12/breathing_ladder/NOTES.md` (§1–§5). This run repeats `breathing_ladder` at a larger basis, extends
rung 2 past 12, replaces the single-level lock criterion with a persistent one, tests the slope of the margin across the split
prime 13, and measures the small primes' Hecke angles on Brandt modules. It proves nothing.

## Disclosure
Seen before: `compute/receipts/2026-11-12_breathing_ladder` (inconclusive: the transform zeros at `J = 48` against `J = 64`
missed the `10⁻²` control by 0.013 at rung 2, `x = 12`, rank 3, `τ ≈ 31.4`; under that verdict every `ζ` zero below 40 was
locked on rung 2 by a low eigenvector at some level, no avoided crossing exchanged locked zeros, two rank swaps at
`x ≈ 2.53, 2.93`, the ground state's first locks on `L`'s 6.02 and 10.24 at `x = 7.125, 8.575`, steep falls of `log λ₁` at
2.1, 4.8, 5.8–6.1, 7.4, 8.3, 9.2). Its data stopped at `x = 12`. Nothing past 12, at `J = 64` on the whole grid, of
persistent locks, or of Hecke angles at primes other than 2, has been computed.

## Part A — the ladder
Objects as in `breathing_ladder/proposal.md` (photon-free form on `widen_budget`'s even Legendre basis; rung 1 `ζ`, rung 2
`ℚ(i)`; the lowest four eigenvalues and eigenvectors; the zeros of their transforms on `(0, 40]`; targets the `ζ` and
`L(s, χ₋₄)` zeros below 40), with:
* `J = 64`, `dps = 70`, `N = 360`; rung 2 `x = 2 + 0.025 k`, `k = 0 … 720` (`2 → 20`); rung 1 `x = 1.5 + 0.0125 k`, `k = 0 … 200`.
* **Persistent lock** (a track): a rank `k` and a target zero `γ` such that on a run of at least 9 consecutive levels the rank-`k`
  transform has a zero within `δ = 0.05` of `γ` at every level of the run. (A chance coincidence does not persist: the
  transform's zeros move with the window.)
* **Handoff at an avoided crossing**: a local minimum in `x` of a gap `λ_{r+1} − λ_r` at `x*` (`r = 1, 2, 3`) together with a
  zero `γ` that has a track of rank `r` ending in `[x* − 0.5, x*]` and a track of rank `r + 1` starting in `[x*, x* + 0.5]`, or
  the same with `r` and `r + 1` swapped.
* `S(a, b)`: the mean slope of `log λ₁` over `[a, b]` on rung 2 (least squares over the grid points in `[a, b]`).

H1 (swapping): on rung 2 at least two avoided crossings carry a handoff.
H2 (the primes never fold): on rung 2 every `ζ` zero below 26 (14.13, 21.02, 25.01) has a track.
H3 (the jump at the split prime 13): `|S(13, 14)| ≥ 2 |S(12, 13)|`.
R1: on rung 2 no swap anywhere (consecutive self-overlaps of ranks 1–4 all `≥ 0.95`). R2: on rung 2 `γ₁ = 14.1347…` has no
track. R3: `|S(13, 14)| < 1.2 |S(12, 13)|`.
Verdict A: positive if H1, H2, H3 hold and every control passes; negative if R1, R2 or R3 holds and every control passes;
inconclusive otherwise. Reported with no verdict: every track (rank, zero, start, end) on both rungs; `S` on every unit
interval of rung 2; the handoffs.

## Part B — the small primes
* Brandt modules `BrandtModule(N)` at the primes `N ∈ {2003, 3001, 4001, 5003}`; Hecke matrices `T_p`,
  `p ∈ {2, 3, 5, 7, 11, 13}`; their eigenvalues with the photon `p + 1` removed once; the Satake angles
  `θ = arccos(λ/(2√p))`, pooled over the four levels for each `p`.
* `D_ST(p)`, `D_PL(p)`: the Kolmogorov–Smirnov distance of the pooled angles' empirical distribution to Sato–Tate
  `(2/π) sin² θ` and to the `p`-adic Plancherel measure `(p + 1)/((√p + 1/√p)² − 4 cos² θ) · (2/π) sin² θ` (normalised, CDF by
  quadrature).

H4: `D_PL(p) < D_ST(p)` at every `p` in the list, and `D_ST(2) > D_ST(13)`. R4: `D_PL(2) ≥ D_ST(2)`.
Verdict B: positive if H4 holds and C6, C7 pass; negative if R4 holds and C6, C7 pass; inconclusive otherwise.

## Controls (any failure makes the verdict of its part inconclusive)
* C1: rung 2 `λ₁` at `x = 3, 4, 5, 6` reproduces `λ^K` (1.5075, 1.4407, 1.1820, 0.36647) to `2·10⁻³`; rung 1 `λ₁(3)` reproduces
  `9.4510·10⁻⁴` to `2·10⁻³`.
* C2: at rung 2 `x ∈ {5, 10, 15, 20}` and rung 1 `x ∈ {2, 3, 4}`, `λ₁ … λ₄` at `J = 64` and `J = 80` agree to relative `10⁻²`,
  and their transforms' zeros below 39 agree to `10⁻²`.
* C3: `Ar_χ` two ways to relative `10⁻²⁰` at every rung-2 point. C4: `L(s, χ₋₄)`'s first zero is `6.020948904697597` to
  `10⁻⁹`. C5: ten grid points recomputed in reverse order agree to `10⁻⁵⁰`.
* C6: at every `(N, p)` the eigenvalue `p + 1` occurs exactly once and every other `|λ| ≤ 2√p + 10⁻⁹` (Deligne's bound).
  C7: the pooled sample size at each `p` equals `Σ_N (dim_N − 1)`.

## NODES
None in the DAG. Context: `RH.ConnesVSQuad.rh_of_toeplitz_kernels`, `riemannHypothesis_of_weil_ground_states` (intake); the
sealed `RH.Plans.DLadder.Low.d2_lines_of_grh`, `RH.Plans.DLadder.ZE8_eq_zeta`. No statement edited.
