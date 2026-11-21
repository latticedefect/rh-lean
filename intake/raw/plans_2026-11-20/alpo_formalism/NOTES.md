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
| `StatementOC.lean`: `OCStep`, `OCStepUpper`, `OCAvg`, `OCAvgUpper`, `RiemannHypothesisOfLowerBounds` | Landau for the tails `Gz − Gchi(χ)` (coefficients `Λ(n)(1 − χ(n)) ≥ 0`): a one-sided bound makes the zeros of `ζ` and `L(χ)` agree with multiplicity; RH from lower bounds for a family with no common zero | **`TailsLandau.lean`** (below) |
| `Statement.lean`: `LandauStep`, `LandauStepEps`, `RHofG` | Landau for the heads `S χ` (coefficients `Λ(n)(1 + χ(n))`) | sealed `GenDoor`, `QiDoor`; the other session's `family_door/FamilyDoor.lean` |
| `StatementFL.lean`: `FamilyLandauC` | a complex family combination `Gz − Re Σ cᵢ GchiC(χᵢ)` | `family_door/FamilyDoor.lean` (natural weights) |
| `StatementFL.lean`: `FamilyLandauCW3` | the same asked only of a weighted average over `m ≥ x^{1−θ−ε}` sample points | not yet; needs the two rows above |
| `StatementCM.lean` | CM types, the forced sums | `plans_2026-11-20/forced_sums/ForcedSums.lean` |
| `DefsOC.lean`: `MellinSgen`, `LSeriesTwistRe`, `LandauEq`, `LogDerivResidue`, `OrderLogDeriv` | the lemmas behind the tails step | inside `TailsLandau.lean` (`landau_cont`, the residue lemma, `orders_of_bound`) |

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

## `TailsLandau.lean` (namespace `RH.TailsLandau`)

Written by an Opus agent to their statements; built here with `sh intake/raw/plans_2026-11-20/alpo_formalism/build_tails.sh`
from the repository root, 24 s (it compiles the other session's `family_door/FamilyDoor.lean` to
`.lake/alpo_formalism_scratch/` and imports it, with the sealed `ChiL`, `ChiNeg3`); no error, no warning; `TailsLandau.out`:
the fourteen printed theorems on `[propext, Classical.choice, Quot.sound]`; 52 theorems. Their tree states `OCStep`, `OCAvg`
and `RiemannHypothesisOfLowerBounds` and (by grep) proves none of them; it proves only the `ζ` case. The argument here is ours.

| statement | what it says |
|---|---|
| `Schi`, `Gchi`, `tailsFluct`, `tailsCoeff`, `tailsCoeff_nonneg`, `tailsFluct_eq` | `tailsFluct χ x = Gz x − Gchi χ x` is the Riesz sum of `Λ(n)(1 − Re χ(n)) ≥ 0` less its `x log x` and linear terms: the tails count of the coin |
| `oc_avg` (their `OCAvg`), `oc_step` (their `OCStep`) | for real `χᵢ ≠ 1`, weights `wᵢ ≥ 0`, `θ > 0`: if `Σ wᵢ (Gz − Gchi χᵢ) ≥ −C x^θ` on `x ≥ 1`, no `L(χᵢ)` with `wᵢ > 0` has a real zero `t > θ`, and at every `s ≠ 1`, `Re s > θ`: `(Σ wᵢ)·ord_s ζ = Σ wᵢ·ord_s L(χᵢ)`; one coin: `ord_s ζ = ord_s L(χ)` |
| `oc_avg_upper`, `oc_step_upper` | the upper-bound twins, with no real zero of the `L(χᵢ)` on `(θ, 1)` as a hypothesis |
| `order_eq_of_tails_lower`, `LFunction_eq_zero_of_tails_lower` | one coin with the bound at `½ + ε` for every `ε`: every zero of `ζ` right of `½` is a zero of `L(χ)` of the same order |
| **`riemannHypothesis_of_tails_lower`** (their `RiemannHypothesisOfLowerBounds`) | door: lower bounds `Gz − Gchi χᵢ ≥ −C x^{½+ε}` for a family (any index type) of real `χᵢ ≠ 1` such that at every `s` right of `½` some `L(χᵢ, s) ≠ 0` give `RiemannHypothesis` |
| `order_eq_chiL_of_tails_lower`, `order_eq_chiNeg3_of_tails_lower`, **`riemannHypothesis_of_coin_tails_lower`** | on our coins: lower bounds on the tails of `χ₋₄` and of `χ₋₃`, with no common zero of `L(χ₋₄)`, `L(χ₋₃)` right of `½`, give `RiemannHypothesis` |

What differs from theirs: `θ < 1` and `0 < Σ wᵢ` are dropped (unused); in the lower-bound forms "no real zero" holds for
every real `t > θ`. `scratch/tails_spec.lean` restates their five `Prop`s on our objects and closes each from these.
How it goes: for `Re s > 2`, `s · zetaReg · Π L(χᵢ) · (transform) = famR` with `famR` entire (the pole at 1 cancels because
`L′/L(1, χ)` is real for real `χ`); the Landau step is the sealed
`nonnegative_mellin_integrable_of_entire_relation_vendored` on `C x^θ − σ·(reader)`; the residue of the continued transform at
`ρ` is `−W·ord ζ + Σ wᵢ·ord L(χᵢ)`, which must vanish; at the largest real zero the sign is wrong. The tails of a coin on the
prime letters are the Brandt level counts of `plans_2026-11-20/level_join/` (dimension minus mass for `χ₋₄`, `χ₋₃`).

The doors' open inputs: the lower bounds on the tails, and that the family has no common zero right of `½`.
