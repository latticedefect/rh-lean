# alpha_digits — results (2026-12-14)

VERDICT: positive

Every check of the Lean statements holds when rebuilt in Sage from the tree's sources (27 checks, 0 failures; no stop).
The hypothesis holds: `F` has degree 16, is irreducible over `ℚ`, and has exactly one real root above 3, inside the Lean
window.

| quantity | value |
|---|---|
| `σ₀, …, σ₁₆` of `B₂(167)` | 15, 4, 50, 34, 278, 284, 1844, 2440, 13342, 21454, 101710, 190513, 804644, 1697726, 6551518, 15148994, 54582398 (= `sigma_values`) |
| `n_c`, `N_{B₆} = Tr T₆₄` | 3 (every row sum), 144 |
| `charpoly B₂(167)` | `(x − 3)(x² + x − 1)Q₁₂`, `Q₁₂` irreducible of degree 12 |
| against LMFDB (post hoc) | `x² + x − 1` and `Q₁₂` are LMFDB's `T₂` charpolys of 167.2.a.a and 167.2.a.b, coefficient for coefficient |
| golden plane | `B V = V G`, rank 2, `G² + G − 1 = 0`; `r = −1`, `b = |r² − 8| = 7`, disc `G` = 5 |
| right-hand side | (32, 122, 243, −625, −145, −147, 28, −125); `137 = N_{B₆} − b = σ₁σ₃ + 1`, `Z_A² = N_{B₆}` |
| `A` from the corner functionals | equal to the Lean literal `cornerA_eq`; `det A = −768`; Smith diagonal (1, 1, 1, 1, 2, 2, 8, 24) |
| certificates | `LU` (rows 5, 6 exchanged, `Π U_ii = 768`) and `M A = 768 I`, `M rhs = 768 c` exact |
| solution of `A c = rhs` | (1, −2, 16, −8, −97, 113, 35, −26), the Lean `digits`; Route 2 gives the same vector |
| `δ` | 22747610304954587/5503765708800000000 = 0.00413309931935934572753301573097660417619… |
| `F = (x − 122 − δ)P − xP'` | degree 16, irreducible over `ℚ`; `(240⁸/2)F` integral; 16 real roots, exactly one above 3 |
| `β*` | 137.035999083999997850019345962678786079768806808409548762467 (roots of `F`; 40 iterations of `f` agree to 1e−100) |
| `f'(β*)` | −0.00025217729 |
| Lean window | `β* − 137.035999083999997850019 = 3.46e−22`, `137.035999083999997850020 − β* = 6.54e−22`; `F(lo) < 0 < F(hi)` exactly |
| kernel certificates | `lo_cert` margin 3.46046e−22, `hi_cert` margin 6.54202e−22 (true in exact arithmetic); the dropped tail `T₁₅(lo) = 3.59e−27` against the Lean bound `σ₁₆/(lo¹⁵(lo − 3)) = 3.61e−27` |
| thesis window (Theorem 6.5 (iii)) | `137.03599908399999 < β* < 137.035999084` holds |

Comparison with data, stated and not used by any check:

| value | `β*` minus it | in its standard uncertainties |
|---|---|---|
| CODATA 2018, 137.035999084(21) | −2.15e−15 | −1.0e−7 |
| CODATA 2022, 137.035999177(21) | −9.30e−8 | −4.4 |

Read: the Lean module's statements are the Sage values. The resolvent's spectrum is LMFDB's: the cusp part of the tree's
`B₂(167)` characteristic polynomial is the product of LMFDB's `T₂` polynomials of the two newform orbits at level 167.
What the Lean does not prove and this run computes: `F`'s degree 16 and its irreducibility, and the 60 digits of `β*`
(the Lean proves 21 decimal places).
