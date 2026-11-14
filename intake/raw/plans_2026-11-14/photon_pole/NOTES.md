# The photon line carries the pole: the photon's Gross Gram at weight `n^{-3/2}` tends to the pole term

Tom 2026-11-14: "what about gross matrixs", "Yes, fix and run", "Yes, write it" (to: put the photon-equals-pole identity of the
`linear_gram` run into Lean, in intake). Context: `compute/receipts/2026-11-14_linear_gram` (RESULTS, "After the run", item 1:
measured cosine of the photon functional with the pole functional `0.959, 0.9914, 0.9983` at `N = 46, 185, 463`, constant
`3.96, 5.85, 7.44` against `ζ(2) N^{1/4} = 4.28, 6.07, 7.63`); the sealed `RH.Thesis.DeBruijnBudget.heightGram_photon_sq`
(the photon's height Gram is `(Σ g(m) σ₁(m))² ⟨𝟙, 𝟙⟩`) and the sealed `RH.Thesis.poleMoment` (`∫ g(w) e^{−w/2} dw`, the pole
term of `weilForm` being `2 · poleMoment²`); `LIVE_PROOF.md` §7.14 rows 16–18 (the photon and the pole, in words).

## What is in the file

`PhotonPole.lean`, namespace `RH.PhotonPole`, compiled by `test.sh` (`PhotonPole.out`: no errors, no warnings, no `sorry`,
every theorem printed has `[propext, Classical.choice, Quot.sound]`); a row of `scripts/intake_modules.tsv`. It imports Mathlib
and four sealed modules, no other intake file.

| theorem | statement |
|---|---|
| `tendsto_riemannSum` | for `ψ` continuous and supported in `[0, b]`: `δ Σ_m ψ(m δ) → ∫₀^∞ ψ` as `δ → 0⁺` (real step; Mathlib has only the lattice `1/n` form) |
| `riemannSum_bounded` | those sums are bounded uniformly in `δ > 0` |
| `sigma_div_eq` | `σ₁(n)/n = Σ_{de = n} 1/d` |
| `photonSum_eq` | the dilation identity: `X⁻¹ Σ_n ψ(n/X) σ₁(n)/n = Σ_d d⁻² · (δ Σ_m ψ(m δ))` at `δ = d/X` |
| `tendsto_photonSum` | `X⁻¹ Σ_n ψ(n/X) σ₁(n)/n → (π²/6) ∫₀^∞ ψ` as `X → ∞` (Tannery over `d`, `hasSum_zeta_two`) |
| `integral_lift` | `∫₀^∞ u^{-1/2} h(−log u) du = poleMoment h` (the change of variable `u = e^{−w}`) |
| `photonSum_lift` | for `ψ(u) = u^{-1/2} h(−log u)`: the sum above is `X^{-1/2} Σ_n h(log(X/n)) n^{-3/2} σ₁(n)` |
| **`tendsto_photonFunctional`** | for `h` continuous, zero for `|w| ≥ A`: `X^{-1/2} Σ_n h(log(X/n)) n^{-3/2} σ₁(n) → (π²/6) · poleMoment h` |
| `tendsto_photonFunctional_sq` | `X⁻¹ Φ_X(h)² → (π²/6)² · poleMoment(h)²` |
| **`photon_heightGram_eq`** | on a sealed `HeckeTower` of level `N` with a `HeckeInnerProduct`, for a finite set `s` of positive indices coprime to `N` outside which `h(log(X/n))` vanishes: `Σ_{m,n ∈ s} c(m) c(n) ⟨T_m 𝟙, T_n 𝟙⟩ = Φ_X(h)² ⟨𝟙, 𝟙⟩`, `c(n) = h(log(X/n)) n^{-3/2}` |

Read together: the height Gram of the photon with the window's coefficients at weight `n^{-3/2}` is `⟨𝟙, 𝟙⟩ Φ_X(h)²` exactly, and
`Φ_X(h)² / X → ζ(2)² · poleMoment(h)²`. The pole term of the sealed Weil form is `2 · poleMoment(h)²`. So the photon line of a
level reproduces the pole term up to the constant `⟨𝟙, 𝟙⟩ ζ(2)² X / 2`.

## How the proof goes

`σ₁(n)/n = Σ_{d | n} 1/d`, so the sum over `n` is a sum over dilations `n = d m`; for each `d` the inner sum over `m` is a
Riemann sum of `ψ` with step `d/X`, weighted by `d⁻²`; each tends to `∫ψ`, all are bounded by one constant, and `Σ d⁻² = π²/6`.
The exponent `3/2` is the one at which the multiplicative form `u^{-1/2} h(−log u)` has `∫₀^∞` equal to `∫ h e^{−w/2}`: the
weight-2 Eisenstein eigenvalue `σ₁(n)` has mean value `ζ(2) n`, which moves the pole of `ζ(s)ζ(s−1)` to where the Weil form's
pole functional sits.

## Against the run

The run's photon functional is `Σ_{1<n<N} g(log n − L/2) σ(n) n^{-3/2}` for an even `g`: this file's `Φ_X(g)` at `X = √N`. The
limit constant `ζ(2) X^{1/2} = ζ(2) N^{1/4}` is the run's `4.28, 6.07, 7.63`.

## What it does not say

* The limit is in the scale `X` for a fixed window `h`. In the run the window widens with the level (`L = log N`); that
  family is not covered, and no rate is proved.
* `photon_heightGram_eq` is at one level: the indices in `s` must be coprime to it. The file does not join the level and the
  scale in one limit (a tower at each scale with `X e^{A}` below its level is needed).
* The pencil metric (where the photon line is negative) is not in the file: the sealed height Gram is the Eichler one.
* Nothing about the cusp part, which the run found does not reproduce the rest of the form at any exponent.
* It is not a step toward `widen_core_ge_three`: the pole term is the part of the form that is known.
