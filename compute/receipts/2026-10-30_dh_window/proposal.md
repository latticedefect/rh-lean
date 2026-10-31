# dh_window — proposal (registered 2026-10-30, before any computation)

Tom: "why are we changing", "we're on a macbook with multi-threading" — run the Davenport–Heilbronn control that the
ground_state receipt named (the prime_weight test was a substitute; this is the registered next test).

## Question
Does the window form's ground-state eigenvalue `λ_min(a)` detect a zero off the line? Three functions, each with a
degree-one functional equation: (DH) Davenport–Heilbronn `f(s) = Σ b(n) n^{−s}`, `b` periodic mod 5 = `[1, κ, −κ, −1, 0]`,
`κ = (√(10 − 2√5) − 2)/(√5 − 1)`; odd, conductor 5; no Euler product; zeros off the line, the first at
`0.8085 + 85.699i` (then `0.6508 + 114.163i`, `0.5743 + 166.479i`). (L4) `L(s, χ₋₄)`: odd, conductor 4, Euler product,
zeros on the line in this range. (Z) ζ: sanity (the band pencil's own form).

## Method
Windows: even, supported in `[−a, a]`, basis `φ_j(w) = (1 − (w/a)²)⁴ P_{2j}(w/a)`, `j < J` (C³ at the ends, so `ĝ`
decays like `τ^{−5}` and a cutoff `T = 200` loses `< 1e−10`). Form (explicit formula, entire `f`): `W(g) = (1/π)∫₀^T
ĝ(τ)² m(τ) dτ`, `m(τ) = k(τ) − 2 Σ_{n < e^{2a}} Λ_f(n) n^{−1/2} cos(τ log n)`, with `k(τ) = log(q/π) + Re ψ(3/4 + iτ/2)`
(odd, conductor `q`) for DH and L4, and for ζ `k(τ) = Re ψ(1/4 + iτ/2) − log π` plus the pole term `2M₀(g)²`,
`M₀(g) = ∫ g cosh(w/2)`. `Λ_f` from `b(n) log n = Σ_{d|n} Λ_f(d) b(n/d)` (exact for any Dirichlet series with `b(1) = 1`;
equals `χ(n)Λ(n)` for L4). `ĝ_j(τ) = 2∫₀^a φ_j(w) cos(τw) dw` by Gauss–Legendre (1600 nodes in `w`), the τ-integral by
Gauss–Legendre degree 30 per unit interval; `λ_min` = smallest generalised eigenvalue of `(W, Gram)` (scipy `eigh`,
float64). Window half-widths `a ∈ {1, 1.5, 2, 2.5, 3, 3.5, 4, 4.5, 5}`; `J = 40 + 30a` and `J + 20` (stability). Runs in
parallel (one process per (function, a)).

## Registered predictions
P1 (POS): DH has `λ_min(a) < 0` for some `a ≤ 5` while L4 and Z have `λ_min(a) ≥ −1e−8` (float noise floor) at every `a`,
stable in `J`. NEG: DH stays `≥ −1e−8` at every `a ≤ 5` (the window form does not see its off-line zero at this size), or
a control goes clearly negative (method error). MIXED otherwise.
P2: the first `a` at which DH goes negative is the first at which the window resolves height 85.7 (DH's ground state then
has its Fourier zeros near DH's on-line zeros below 85 and a non-real pair near `85.699 ± 0.31i`; reported, not scored).
Cap 45 min; verdict in RESULTS.md; §8 entry if NEG.

## Repair before the registered run (2026-10-30 21:2x)
The timing probe (ζ at `a = log(2.99)/2`, `J = 30`) gave a Gram condition number `9e15` with `(1 − u²)⁴P_{2j}(u)` and a
spurious `λ_min = −0.062` (the next eigenvalue, `4.9e−8`, matched the band pencil's ground state). The basis is replaced by
`(1 − u²)⁴ P^{(8,8)}_{2j}(u)` (Jacobi polynomials orthogonal for the weight `(1 − u²)⁸`): the same function space, a diagonal
Gram. The ζ sanity check is re-run before the registered runs and must give `λ_min ≥ −1e−8` with ground-state zeros near γ₁.
Second repair (same probe, `J = 40`: `λ_min = −1.6e−8`, quadrature error): `T = 300`, τ-degree 60 per unit interval,
2400 `w`-nodes. The noise floor for the verdict is set by the ζ check at the run's largest `J` (reported).
