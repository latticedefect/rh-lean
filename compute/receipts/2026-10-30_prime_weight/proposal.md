# prime_weight — proposal (registered 2026-10-30, before any computation)

Tom: "did you write it down and then try the next test". Follow-up to `ground_state` (POS): what keeps `λ_min(x) ≥ 0`?
The Davenport–Heilbronn control (no Euler product, a zero off the line) needs a window resolving height ≈ 85.7 — about
20× the present one and a pencil in the hundreds; not run now. The cheap direct test: deform the arithmetic input.

## Method
The band pencil at `x₀ = 2.99`, `T = 45`, `J = 20` (ground state stable in J, receipt ground_state) with the prime-2
weight scaled by `λ`: `m_λ(τ) = archKernel τ − λ·√2·log 2·cos(τ log 2)`, `μ_λ = archKernel 45 − λ·√2·log 2`. Compute
`λ_min(λ)` for `λ ∈ {0, 0.5, 0.9, 0.99, 0.999, 0.9999, 1, 1.0001, 1.001, 1.01, 1.1, 1.5}`, the critical `λ*` with
`λ_min(λ*) = 0` by bisection (if a sign change occurs in `[0, 2]`), the derivative `dλ_min/dλ` at 1 (finite difference
`±1e−6`), and the ground state's real Fourier zeros at `λ = 0.99, 1, 1.01` against `γ₁, γ₂, γ₃`. mpmath 40 digits,
Gauss–Legendre degree 40.

## Registered predictions
P1: positivity at 2.99 is razor-thin in the prime weight: `|λ* − 1| < 1e−4`. NEG if no sign change in `[0, 2]` or
`|λ* − 1| > 0.1`; MIXED otherwise.
P2: the ground state's zeros sit on `γ₁, γ₂` only at `λ = 1` (the arithmetic value): at `λ = 0.99` and `1.01` the nearest
zero to `γ₁` is at least 10× farther than at `λ = 1`.
Cap 30 min; verdict in RESULTS.md; §8 entry if NEG.
