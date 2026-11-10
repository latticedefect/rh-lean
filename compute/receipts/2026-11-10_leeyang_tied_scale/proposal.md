# leeyang_tied_scale — proposal (registered 2026-11-10, before any computation)

Tom: "and ruelle", "Yes, test it" (the normalized Lee–Yang form, the one input left on that route after
`intake/raw/plans_2026-11-10/coupled_nogo/CoupledNoGo.lean`).

## The question in its sharp form (a derivation, not Lean)
The sealed door `RH.ConnectRuelle.rh_of_leeYang_ising_diagonal` asks for ferromagnets `J ≥ 0` on `N` sites, `β = 1`, scales `σ`
and constants `c` with `c · e^{−iσNt/2} · Z_J(e^{iσt}) → Ξ(t) = ξ(½ + it)` locally uniformly on ℂ, where `Z_J(z) = Σ_k a_k z^k`,
`a_k = Σ_{|S| = k} exp(−2 cut_J(S))`. That approximant is `2π/σ`-periodic up to sign; its zeros are `θ/σ` for the Lee–Yang roots `e^{iθ}`.
Put every zeta zero `γ_j ≤ π/σ` on the circle at angle `σγ_j`:
`P_{M,σ}(z) = ∏_{j ≤ M} (z² − 2 cos(σγ_j) z + 1)`, `M = #{γ_j ≤ π/σ}`, `N = 2M`. Then the approximant is
`W_{M,σ}(t) = ∏_j (1 − sin²(σt/2)/sin²(σγ_j/2))`. If the zeros are real, `W_{M,σ} → Ξ/Ξ(0)` locally uniformly as `σ → 0`: termwise
error `O(σ² t²)`, summed over `M ~ (1/2σ) log(1/σ)` terms, plus the tail `Σ_{γ > π/σ} t²/γ² = O(σ log(1/σ) t²)`. So, assuming RH,
`XiIsLeeYangLimit` holds as soon as each `P_{M,σ}` is a ferromagnetic diagonal partition function up to a constant (the inverse Lee–Yang
problem). This construction uses the zeros, so it bears on whether `XiIsLeeYangLimit` is RH-equivalent or strictly stronger; it is not a
route to proving RH.

## Disclosure
Seen before: `intake/raw/thesis_rh/sage/286_inverse_leeyang_zeta_zeros.sage` (2026-09-03) solved the inverse problem for the first
`n ≤ 7` pairs with `J ≥ 0` (angle error ~4e−9) at a scale chosen to maximise the coefficient ratio, not tied to `π/σ` (zeros between
`γ_n` and `π/σ` were left out, so its `W` does not have the periodic structure above). `J_min` fell to 1.7e−13 at `n = 7`. Nothing of
this run has been computed.

## QUESTION
For `M = 1 … 7` and `σ` tied to the zeros (`σγ_M ≤ π < σγ_{M+1}`), is `P_{M,σ}` the diagonal partition function of a ferromagnet on
`2M` sites, and does `W_{M,σ}` approach `Ξ/Ξ(0)` on the disc `|t| ≤ 10`?

## Quantities (method fixed before the run)
* `γ_j` by mpmath `zetazero` (dps 30), `j ≤ 8`. For each `M`, three scales `σ = π / (γ_M + f (γ_{M+1} − γ_M))`, `f ∈ {¼, ½, ¾}`.
* Coefficients of `P_{M,σ}` normalised `a_0 = 1`. Necessary conditions for a ferromagnet (`β = 1`, `J ≥ 0` gives every subset weight
  in `(0, 1]`): `a_k > 0` and `a_k ≤ C(2M, k)` for every `k`. Reported: `min_k a_k`, `max_k a_k / C(2M, k)`.
* Inverse problem: `J` symmetric, zero diagonal, `J_ij ≥ 0`, upper triangle free; minimise `Σ_{k=1}^{2M−1} (log a_k(J) − log a_k)²` by
  scipy `least_squares` (bounds `[0, ∞)`, `trf`, `xtol = ftol = gtol = 1e−15`, `max_nfev = 20000`), 12 starts `J ~ U[0, 1]`, numpy seed
  `20261110 + 100 M + round(4f)`; all `2^{2M}` subsets enumerated. Reported for the best start: residual `r = max_k |log a_k(J) − log a_k|`,
  realised root angles against `σγ_j` (max error), `J_min` over positive entries, number of zero entries, `J_max`.
  Solved: `r ≤ 1e−8`.
* Convergence: on the grid `t = ρ e^{iφ}`, `ρ ∈ {0, 0.5, …, 10}`, `φ = 2πk/24`, the relative sup error
  `E(M, σ) = max |W_{M,σ}(t) − Ξ(t)/Ξ(0)| / max |Ξ(t)/Ξ(0)|`, `Ξ` from mpmath (`ξ(s) = ½ s(s−1) π^{−s/2} Γ(s/2) ζ(s)`, dps 30); and the
  same error `E_J` for the fitted ferromagnet's own normalised approximant `e^{−iσMt} Z_J(e^{iσt}) / Z_J(1)`.
* Solver control: a random ferromagnet `J₀ ~ U[0, 1]` on 10 sites (seed 7); its `a_k(J₀)` as target; the solver must reach `r ≤ 1e−8`.

## HYPOTHESIS
H: for every `M ≤ 7` some registered `σ` passes both necessary conditions and is solved; and the best `E(M, σ)` over the registered `σ`
decreases from `M = 3` to `M = 7` (`E(7) < E(3)`).

## WHAT WOULD REFUTE IT
* R1: for some `M ≤ 7`, every registered `σ` violates a necessary condition, or no start reaches `r ≤ 1e−4`: the tied-scale construction
  fails at that `M` (a negative about this construction, not about `XiIsLeeYangLimit` in general: other `σ`, more sites per zero, or
  approximate zero placement are not tested).
* R2: `E(7) ≥ E(3)`: the derivation's convergence is not visible at these sizes.

## Verdict rule
* positive: H holds and the solver control passes.
* negative: R1 holds and the solver control passes.
* inconclusive: anything else (including a failing solver control, or R2 alone).

## NODES
RH_ConnectRuelle_rh_of_leeYang_ising_diagonal, RH_ConnectRuelle_rh_of_xiIsLeeYangLimit (context only; no statement edited).
