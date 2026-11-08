# blacker2026holographicbanners — "Holographic Banners" (Blacker, Hartnoll, 2026)

PDF: `blacker2026holographicbanners.pdf` (35 pages), arXiv:2604.02514v1 [hep-th], 2 Apr 2026, sha256 `84962f68…b68b0`, fetched from
`https://arxiv.org/pdf/2604.02514` on 2026-11-08 (Tom: "and look at the ensemble method and https://arxiv.org/abs/2604.02514").
Read in full, pp. 1–35. Nothing here is verified; the paper's claims are its own.

## What it claims
- The on-shell action of an eternal AdS black hole as a function of left/right/future/past boundary data, `S[φ^L, φ^R, φ^F, φ^P]`
  (a "holographic banner"), obeys the Hamilton–Jacobi equation in all four arguments (§§1, 3).
- For a scalar in planar AdS-Schwarzschild: matching across horizons (17)–(18), current conservation (27), the banner (37) in terms of
  exterior and interior Green's functions and the phase matrix `M = [[e^{iΘ}, e^{−iΘ}], [e^{−iΘ}, e^{iΘ}]]` (36); the future-interior
  semiclassical state (45)–(49). For BTZ explicitly (52)–(57), with `1/G^{F+}` containing `−Re ψ(½(Δ + iω̂))` (92).
- BKL (§5): on half the `SL(2, ℤ)` fundamental domain, wavepackets spread with Lyapunov exponent 1, mixing time `τ_mix = log(k₀/Δk)`
  (74), doubly exponential collapse of the volume (76); the ensemble of boundary theories (§5.2): `var = E[var] + var[E]` (81) and
  `τ_ens = log(k̄₀/Δ_cl k₀)` (82).

## What was tested
Throwaway runs at the pin, not filed: the factorisation (36) and `det M = 2i sin 2Θ`; the step `(iπ/2) coth(π/2 (ω̂ + iΔ)) =
(π/2) cot(π(Δ − iω̂)/2)` in (92). With the digamma reflection now in intake (`digamma_sub_digamma_one_sub`,
`intake/raw/plans_2026-11-08/dedekind_gaussian/`), (92) is `1/G^{F+} = log(z_F/z_H) − γ − ½[ψ(½(Δ + iω̂)) + ψ(½(2 − Δ + iω̂))]`; at
`Δ ∈ {½, 3/2}` the bracket is the `Γ_ℂ` factor, the sum of `ζ`'s and `L(·, χ₋₄)`'s digamma kernels (`RH.LPMargin.arch_split`); not
written in Lean.

## Bearing on this repository
No number theory: no ζ, no primes, no positivity statement. The ensemble of §5.2 is the law of total variance and a mixing time; it
supplies nothing to a route. The billiard is the 4D one already sealed as `RH.BerryKeating.Modular` (0 routes). Nothing in it
closes `widen_core`.
