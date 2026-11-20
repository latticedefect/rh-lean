# icosian_latch — the latch with icosian Brandt towers (the H4 fold's icosians) against ζ of ℚ(√5) (2026-11-20, quick test)

Tom, 2026-11-20: "fold into the latch". `scratch/icosian_latch.py` (`.out`, `.json`): Eichler orders `𝕀 ∩ π𝕀π⁻¹` of the
icosian ring (`compute/sage/icosian_167`, `ic_core` unchanged; the build and class steps with the level as a parameter) at the
inert levels `l = 47, 67, 97, 127, 167, 227, 257` (`h = 38 … 1102`, every mass `(l² + 1)/60` exact, Eichler symmetry exact);
Hecke prime `(2)` (norm 4, Ramanujan `|t| ≤ 4`: the largest cusp `|t|` is 3.9929–4.0000); ζ_K's deficit
`D_K = Σ_γ 16 sin²(γ log 4) ĝ²` by the explicit formula (kernel `2k + log 5`, `Λ_K = Λ(1 + χ₅)`, no zero); windows
`x = 2 … 11`; 1252 s.

| choice | spread over the 7 windows | with the level |
|---|---|---|
| W0 every cusp form, weight 1, all lifts | 2.65 | frozen (2.652–2.656 from `h = 38` to 1102) |
| W1 lifts weighted by ζ_K's smooth zero density `(2 log(τ/2π) + log 5)/2π` | 1.29 | frozen (1.291–1.298) |

Against ζ with `q = 2` (`latch_battery`, the same 7 windows): W0 4.47, W1 1.39. The icosian towers sit closer (the lifts of
`(2)` are twice as dense, period `2π/log 4`), and the shape is frozen again: the Brandt side's limit is the smooth density,
and the residual (W1 per window 0.84 … 1.09) is ζ_K's fluctuating (prime-sum) part, which no level adds. The reason, from the
new-physics survey: H-283 (`thesis_final/16_riemann_hypothesis/proof.md`), Gross's trace formula with Serre's equidistribution,
`(12/(p−1)) Tr B_p(m) → [m a square]`: equal-weight Brandt witnesses tend to a comb with no zeros in it.
