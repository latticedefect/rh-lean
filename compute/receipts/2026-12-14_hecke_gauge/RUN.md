# hecke_gauge — 2026-12-14

Tom, 2026-12-14: "put it all in the tree" (the gauge theory whose class law is the Hecke angle law: Kazakov–Migdal on a
cycle, the Hecke weight as a plaquette action, the class-route core, the swing, colour).

The Lean is `Vendor/Whole/Dec14/HeckeGauge/HeckeGauge.lean` (`RH.HeckeGauge`). It proves the Kazakov–Migdal determinant on
`C₁` and `C₂` at diagonal torus links only. This run checks the general cycle `C_n` with arbitrary `SU(2)` links, and
checks the module's other statements numerically. Earlier runs: `2026-12-14_hecke_angle_law` (the law's moments and the
Wilson comparison), `2026-12-13_class_gauge_bridge` (`β*(q)`). Neither computed a Kazakov–Migdal or Ihara determinant.

## Proposal (written before the run)
- QUESTION: Does `det(M − uA_U) = ((1 − r)² letter(r, θ_H))²` with `r = uⁿ` hold on every cycle `C_n`, `n = 1..8`, for
  arbitrary (non-diagonal) `SU(2)` links `U_e`, `θ_H` the class angle of the holonomy round the cycle, and is it the
  extended Ihara determinant `det(1 − uW_U)` (Matsuura–Ohta (2.11) with `n_E = n_V`)? Second, the 2D strip gap per
  plaquette of the Hecke weight, `log(3q)`, against the Wilson weight's `−log c₂(β*(q))` at the class–gauge coupling.
- HYPOTHESIS: on every `C_n`, `n ≤ 8`, at 24 random `SU(2)` link sets and `u ∈ (0, 1)` (including `u = q^{−1/n}`,
  `q = 2, 3, 5, 7`), both determinants equal `((1 − uⁿ)² letter(uⁿ, θ_H))²` to relative error `1e−9`. Context, not the
  claim: the Hecke gap `log(3q)` is larger than Wilson's at `β*(q)` at `q = 2, 3, 5, 7, 11, 13`.
- REFUTES: any `(n, links, u)` with relative error `> 1e−9` in either determinant. Stop (a Lean statement contradicted):
  the `C₁` or `C₂` torus determinant differs from its closed form beyond `1e−12`; the partial-sum identity or the limit of
  the character expansion fails beyond `1e−20`; a normalised coefficient by quadrature differs from `q^{−j}/(2j + 1)`
  (even) or `0` (odd) beyond `1e−20`, or one with `k ≥ 1` exceeds `c₂`; the swing endpoints, `coth² η`, `tanh K = 1/q`,
  the rates `max(κ, a²) = κ = sech² η`, the decay rate (`log cosh η` when `(q + 1)² ≤ 8q`, `½ log 2` otherwise), the
  Ihara–Bass factorisation, the pole hopping `1/(q + 1)`, the cusp bound or the rank-2 vacuum fail beyond `1e−20`.
- NODES: (none)

## Run
- command: `sage -python compute/sage/hecke_gauge/hecke_gauge.py > compute/receipts/2026-12-14_hecke_gauge/log.txt`
- python: Sage's Python 3.14.3 with mpmath 1.4.1, numpy 2.4.4 (SageMath 10.9, 2026-05-04)
- machine: Darwin arm64
- repo commit: 9502b157b25fc17d29e6eb58664601e20cdc609f (script, Lean module and this file uncommitted at the run)
- parameters: determinants in numpy `complex128`; random `SU(2)` links from normalised Gaussian 4-vectors, seed
  `20261214`; the `4n × 4n` gKM operator with tuning `1 + u²` (degree 2) and links `U ⊗ Ū`; the `8n × 8n`
  non-backtracking matrix of Matsuura–Ohta (2.9); `θ_H = arccos(½ Re tr H)`, `H` the ordered product of the links. Everything
  else in mpmath at 40 digits: the character expansion summed to 600 terms; the coefficients by `mp.quad` on `[0, π]` split
  at quarters, `k = 0..12`; `β*(q)` by 200 bisection steps on `I₂(2β)/I₁(2β) = sech(½ log q)`; the swing on 4001 equally
  spaced angles in `[0, π]` (`θ = 0` and `π/2` among them); 200 random `(q, u, λ)` for the Ihara–Bass checks.
- wall time: 37.5 s
- log: log.txt. One run.
