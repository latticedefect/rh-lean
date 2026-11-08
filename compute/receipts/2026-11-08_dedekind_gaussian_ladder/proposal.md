# dedekind_gaussian_ladder — proposal (registered 2026-11-08, before any computation)

Tom: "Dedekind ζ(ℚ(i)) route" (a second route beside `widen_core`, from De Clerck–Hartnoll–Yang, arXiv:2507.08788, §5.3:
`ζ_{ℤ[i]} = ζ · L(·, χ₋₄)`). Every zero of `ζ` is a zero of `ζ_{ℚ(i)}`, so a photon-free positivity ladder for `ζ_{ℚ(i)}`
would be a route to RH (intake `intake/raw/plans_2026-11-08/dedekind_gaussian/DedekindGaussian.lean`: `weilFormK`, `PFLevelK`,
the door `riemannHypothesis_of_dedekindGaussian_ne_zero`, `weilFormK_three`). This run measures how that ladder is
conditioned against `ζ`'s.

## The forms
On even windows on `[−a, a]`, `a = log(x)/2`, with zero pole moment (the pole of `ζ_{ℚ(i)}` at `s = 1` is the pole of `ζ`):
* `W_x = arch − 2 Σ_{m<x} Λ(m) m^{−1/2} A_g(log m)` (the sealed `weilForm`; `widen_budget`'s matrices, unchanged);
* `W^χ_x = arch_χ − 2 Σ_{m<x} Λ(m) χ₋₄(m) m^{−1/2} A_g(log m)`, `arch_χ = (1/π)∫₀^∞ ĝ² k_χ`, `k_χ(τ) = Re ψ(¾ + iτ/2) + log 4 − log π`;
* `W^K_x = W_x + W^χ_x`, prime weights `Λ(m)(1 + χ₋₄(m)) ≥ 0`.
`λ(x)`, `λ^K(x)`: minima of `W_x/‖g‖²`, `W^K_x/‖g‖²` on pole-free windows (the `m = x` term is 0 at the edge in both).

## Disclosure
Nothing of this run has been computed. Derived by hand before the run (not in Lean; the digamma reflection is not at the pin):
`Re ψ(¾ + iτ/2) − Re ψ(¼ + iτ/2) = π sech(πτ)`, so `k_χ − k = π sech(πτ) + log 4 > 0`, and in `w`-space
`arch_χ = arch + log 4 · A_g(0) + ∫₀^{2a} A_g(y) sech(y/2) dy`. At level 3 the twisted comb is 0 (`χ₋₄(2) = 0`, `A_g(log 3) = 0`;
`primeCombChi_three` in Lean), so `W^K_3 = 2W_3 + √2 log 2 · A_g(log 2) + log 4 ‖g‖² + ∫ĝ² sech(πτ) ≥ (2λ(3) + log 4 − √2 log 2)‖g‖²`:
expected `λ^K(3) ≥ 0.4077`. Under GRH for `L(·, χ₋₄)`, `W^χ ≥ 0` on every window, so `λ^K(x) ≥ λ(x)` at every level; the first zero
of `L(·, χ₋₄)` is at height ≈ 6.02 (below `ζ`'s 14.13), so the gain is expected to shrink as the windows widen. Seen before:
`widen_budget` (2026-11-01): `λ(3) = 9.451e−4`, `λ(4) = 9.855e−8`, `λ(5) = 3.126e−12`, `λ(6) = 8.182e−17`, `λ(8) = 1.05e−21`,
`λ(9) = 1.37e−26`, unconverged in `J` from `n = 9`.

## QUESTION
Along the ladder `x = 3, …, 12`, is the pole-free `ζ_{ℚ(i)}` form better conditioned than `ζ`'s by at least an order of magnitude:
`λ^K(x) ≥ 10 λ(x) > 0` at every level where both are converged?

## Quantities (method fixed before the run)
* `widen_budget.py`'s `level(mp, data, nodes, x, J, 1)` unchanged (exact autocorrelation cache `polys 80`, regenerated; Gauss–Legendre
  `N = 300`), for `x ∈ {3, …, 12}`, `(J, dps) ∈ {(80, 100), (60, 100), (80, 150)}`.
* `arch_χ` two ways: (i) `widen_budget`'s `w`-space formula with `e^{−y/2} → e^{−3y/2}` and the constant `+ log 4`; (ii) `arch + log 4 · G + S`,
  `S_ij = ∫₀^{2a} f_ij(y) sech(y/2) dy` from the same cache. Their maximal entrywise difference relative to the largest entry is reported.
  `W^χ` uses (i).
* `λ(x)`, `λ^K(x)`: `widen_budget.cmin` (Householder reduction of the pole vector in `G`-orthonormal coordinates). Also reported:
  `λ^χ(x)` = the minimum of `W^χ_x/‖g‖²` on all even windows (no constraint; `L(·, χ₋₄)` has no pole).
* Check stage: `k_χ(τ) − k(τ) − π sech(πτ) − log 4` at 20 points `τ ∈ [0, 40]`, mpmath digamma, dps 50.
* Converged at `x`: relative change ≤ 5e−4 between `J = 60` and `J = 80` (dps 100) and between dps 100 and 150 (`J = 80`), for both
  `λ(x)` and `λ^K(x)`.

## HYPOTHESIS
H: at least the levels `x = 3, 4, 5, 6` are converged, and at every converged level `λ^K(x) ≥ 10 λ(x) > 0`.

## WHAT WOULD REFUTE IT
* Some converged level with `λ^K(x) < 10 λ(x)`: no order-of-magnitude gain there (a numerical negative for this route's conditioning,
  not about RH).

## Controls (any failure makes the verdict inconclusive: computation suspect)
* `λ^K(x) ≥ λ(x)` at every converged level (implied by GRH for `L(·, χ₋₄)`, verified far beyond these heights).
* `λ(x)` reproduces `widen_budget` at `x = 3, 4, 5, 6` to 3 significant digits.
* The two `arch_χ` matrices agree to relative 1e−20; the `k_χ − k` identity holds to 1e−30 at all 20 points.

## Verdict rule
positive: H holds and every control passes. negative: the refutation holds at a converged level and every control passes.
inconclusive: anything else (including fewer than four converged levels). A positive is a numerical statement about conditioning only;
the `ℚ(i)` ladder still needs its own photon-free door (`PFLevelK` at every level ⇒ `ζ_{ℚ(i)}` zero-free on `Re s > ½`), which is not built.

## NODES
RH_Stitch_TransferStep_widen_core, RH_Stitch_TransferStep_widen_core_iff, RH_Stitch_B2_autocorr_endpoint_zero (context only; no
statement edited).
