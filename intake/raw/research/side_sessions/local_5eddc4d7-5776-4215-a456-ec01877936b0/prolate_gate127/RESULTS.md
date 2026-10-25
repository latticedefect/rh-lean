# Gate 127 rerun (2026-10-20)

Scripts: `a_exact_jacobi.py` (step A), `bcd_gate.py` (steps B–D), output `bcd_gate.out`.

## A. The throat Jacobi matrix is exact
The throat measure ν (∫e^{ius}dν = 1/√cosh u = ⟨ξ|U_u|ξ⟩) is the Meixner–Pollaczek weight with λ = ¼.
Its Jacobi matrix has a_n = 0 and b_n = √(n(n−½)). Checked in exact rationals from the moments of
1/√cosh for n ≤ 59 (m₀ = 1, m₂ = ½, m₄ = 7/4).

## B. 127's Lanczos failure is the grid, not precision
127's double-precision b_n and an mp (40-digit) Lanczos with full double reorthogonalization on the
same grid agree to all digits. Both depart from the exact b_n at n ≈ 25 (error 4e−10 at n = 25,
0.62 at n = 40) and saturate at 40 = 80/2. That is the Jacobi matrix of ν cut off at |s| ≤ 80.

## C. e₀ᵀcos(uJ_N)e₀ → 1/√cosh u
It converges at every u tested, but resolving u needs N of roughly 6e^u:

| u | N for error < 1e−10 |
|---|---|
| log 13 | 100 |
| log 29 | 200 |
| log 97 | 800 |
| log 199 | 1600 |
| log 499 | 3200 |
| 3 log 499 | not by 3200 |

At 127's sizes (N ≤ 50), the prime terms with p ≳ 30 are not represented.

## D. Gate with prime terms c·cos(m log p·J), c as in 127
| size | P_max | prec | dim(Sonin) | min eig |
|---|---|---|---|---|
| 15 | 200 | mp40 | 0 | +0.69 |
| 20 | 300 | mp40 | 1 | −0.32 |
| 30 | 400 | mp40 | 0 | +0.14 |
| 40 | 500 | mp40 | 0 | +0.09 |
| 50 | 500 | mp40 | 1 | −0.006 |
| 100 | 500 | f64 | 1 | −0.25 |
| 200 | 500 | f64 | 1 | −0.40 |
| 400 | 500 | f64 | 1 | −0.48 |
| 800 | 500 | f64 | 1 | −0.50 |

dim(Sonin) = 2 = N₋ does not appear at any size. From N = 100 to 800 there is 1 negative eigenvalue,
with min eig settling near −0.5. Caveat: at N ≤ 800 the terms with p^m ≳ 130 are still unresolved
(step C), so the large-N rows are not converged in the prime terms.

## Lean
`OAI/Bridge/JacobiTower.lean` (openai-math fork): `jacobiTower`, the exact Jacobi tower on ℓ² as a
`HilbertPolya.Tower`, with self-adjointness proved. Open (`sorry`): `jacobi_throat`, the Gauss-quadrature
convergence to `Throat.throat`.
