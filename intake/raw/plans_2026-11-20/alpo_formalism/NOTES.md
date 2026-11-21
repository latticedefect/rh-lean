# alpo_formalism — the outside tree's analytic layer, statement file by statement file, proved on our objects (2026-11-20)

Tom: "okay drop the phi4 its the quadrature... I thought we read his lean and were incroproating it GBZ", "I don't need my
work proof path I just need the proof and the we use simialr machinery". "GBZ" is their `Gzbar`. Their statement files
(`.lake/alpo/x/lean/src/Formalism/Statement*.lean`, `DefsOC.lean`; 307 lines, read as text, nothing built or imported) are
the specification; the definitions and proofs here are ours.

## Their analytic layer against ours

| their file | what it states | ours |
|---|---|---|
| `StatementOC.lean`: `Sz`, `Gz` | `Sz x = Σ Λ(n)(x/n − 1)`, `Gz = Sz − x log x + (1 + γ)x` | sealed `RH.GzDoor.Sz`, `Gz` (the same) |
| `StatementU.lean`: `ZetaLandau`, `ZetaLandauEps` | a one-sided bound `s₀ Gz ≤ C x^θ` gives `ζ ≠ 0` right of `θ` | sealed `RH.GzDoor.riemannHypothesis_of_Gz_bound`; intake `RH.Remark` (with an exponent) |
| `StatementU.lean`: `Gzbar`, `wavg`, `GzLipschitz`, `SampleAverageApprox`, `RiemannSumApprox`, `ZetaLandauBar`, `ZetaLandauBarEps` | the dilation average `Gzbar x = ∫₁² u·Gz(x/u) du`, its Riemann-sum quadrature, Landau for the average | **`GzbarQuadrature.lean`** (below) |
| `StatementOC.lean`: `OCStep`, `OCStepUpper`, `OCAvg`, `OCAvgUpper`, `RiemannHypothesisOfLowerBounds` | Landau for the tails `Gz − Gchi(χ)` (coefficients `Λ(n)(1 − χ(n)) ≥ 0`): a one-sided bound makes the zeros of `ζ` and `L(χ)` agree with multiplicity; RH from lower bounds for a family with no common zero | `TailsLandau.lean`, being written |
| `Statement.lean`: `LandauStep`, `LandauStepEps`, `RHofG` | Landau for the heads `S χ` (coefficients `Λ(n)(1 + χ(n))`) | sealed `GenDoor`, `QiDoor`; the other session's `family_door/FamilyDoor.lean` |
| `StatementFL.lean`: `FamilyLandauC` | a complex family combination `Gz − Re Σ cᵢ GchiC(χᵢ)` | `family_door/FamilyDoor.lean` (natural weights) |
| `StatementFL.lean`: `FamilyLandauCW3` | the same asked only of a weighted average over `m ≥ x^{1−θ−ε}` sample points | not yet; needs the two rows above |
| `StatementCM.lean` | CM types, the forced sums | `plans_2026-11-20/forced_sums/ForcedSums.lean` |
| `DefsOC.lean`: `MellinSgen`, `LSeriesTwistRe`, `LandauEq`, `LogDerivResidue`, `OrderLogDeriv` | the lemmas behind the tails step | with `TailsLandau.lean` |

## `GzbarQuadrature.lean` (namespace `RH.GzBar`)

Written by an Opus agent to their statements; compiled here with `lake env lean` in 6 s: no error, no warning;
`GzbarQuadrature.out`: the eleven printed theorems on `[propext, Classical.choice, Quot.sound]`; 49 theorems, 7 definitions;
imports the sealed `Vendor.Whole.Nov20.GzDoor` and `Vendor.Nov15.DilationDoor`.

| statement | what it says |
|---|---|
| `Gzbar`, `wavg` | `Gzbar x = ∫ u in 1..2, u · Gz(x/u)`; `wavg xs ω x f = Σ_j ω_j (x/xs_j) f(xs_j)` |
| `gz_lipschitz` (their `GzLipschitz`) | for `t, t′ ≥ ½`: `|Gz t| ≤ 24t` and `|Gz t − Gz t′| ≤ 24|t − t′|` (Mertens' bound on `Σ_{n ≤ y} Λ(n)/n` from `log n! = Σ Λ(d)⌊n/d⌋` and Mathlib's Chebyshev bound) |
| `sample_average_approx` (their `SampleAverageApprox`) | a weighted average of `Gz` at points within `η` of `x` (in `[x/2, x]`) is within `48 η x` of `Gz x` |
| `riemann_sum_approx` (their `RiemannSumApprox`) | the `m`-point Riemann sum at `x/(1 + (j + 1)/m)`, weights `1/m`, is within `72 x/m` of `Gzbar x` |
| `zeta_ne_zero_of_Gzbar_bound`, `zeta_ne_zero_of_Gzbar_eps`, `zetaLandauBarEps`, `zetaLandauBar` | a one-sided bound on `Gzbar` at exponent `θ` gives `ζ(s) ≠ 0` for `Re s > max θ ½` |
| **`riemannHypothesis_of_Gzbar_bound`** | door: `s₀·Gzbar x ≤ C x^{½+ε}` for every `ε` gives `RiemannHypothesis` |
| `zeta_ne_zero_of_quadrature`, **`riemannHypothesis_of_quadrature`** | door: if for every `ε` and every large `x` some `m ≥ x^{½−ε}` has `s₀·(the m-point Riemann sum of Gz) ≤ C x^{½+ε}`, then `RiemannHypothesis`: the bound is asked of about `√x` samples of `Gz` on `[x/2, x]` |

What differs from theirs: for `θ < ½` their doors conclude `ζ ≠ 0` right of `θ`, ours right of `max θ ½` (our Landau step,
`landau_core`, reads zeros right of `½` only); for `θ ≥ ½` the statements agree. The range `x/u < 1` is handled by a reader
`rbar` built from the sealed `Gint` cut to zero below 1, whose transform is exactly `W(s)` times that of `Gz`'s reader,
`W(s) = ∫₁² u^{1−s} du = (2^{2−s} − 1)/(2 − s)`, entire with no zero for `Re s < 2`; `rbar` is `Gzbar(x) x^{−1/2}` for
`x > 2`. Their `chebyshevWeightedAverage` (the average `FamilyLandauCW3` uses) is `wavg` with samples
`x / sin²((2j + 1)π/(4m))` and weights `1/m`, approximating `(1/π) ∫₀^π sin²(φ/2) Gz(x / sin²(φ/2)) dφ`; its samples reach
about `x m²`, so it is a different average from `Gzbar`'s. Not done: their doors for `θ < ½`; a door for the
Chebyshev-weighted average; `FamilyLandauCW3`.

The doors' open input is the one-sided bound itself; nothing here supplies it.
