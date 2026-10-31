# rung_x2 — proposal (registered 2026-10-30, before any computation)

Tom: "go at the x < 2 rung in lean"; "this route feel scattered … your shortcut alternative vs. doing what I asked".
Question: the prime-free rung (Weil positivity for every window at every level `x < 2`, where the comb is empty) via the
thesis's band theorem at a base `x₀ < 2`: how large is the `hM` margin there, and how small can `(T, J)` be?

## Method
`compute/sage/band_sweep/band_sweep.py` generalised to a base `x₀` (argument) with `m(τ) = archKernel τ − 2·D_{x₀}(τ)`,
`D_{x₀} = 0` for `x₀ < 2`, `μ = archKernel T − 2·combMass x₀` (`= archKernel T` below 2); same pencil, same `hδ`/`hS`
feasibility rule, mpmath 40 digits, Gauss–Legendre degree 40 (80 to check). Bases `x₀ ∈ {1.5, 1.8, 1.99}`,
`T ∈ {8, 10, 12, 15, 20}`, `J = 2…20`.

## Registered predictions
POS = at `x₀ = 1.99` some feasible `(T, J)` with `J ≤ 12` and `λ_min ≥ 1e−3` (a Lean proof needing ≈ 3 digits per
entry); MIXED = feasible only with smaller margins or larger `J`; NEG = infeasible at 1.99 for every `(T, J)` tried.
Cap 30 min; verdict line in RESULTS.md; §8 entry if NEG.
