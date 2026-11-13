# The odd sector at level 11/5, carried by the prime 2

Tom 2026-11-12: "chase", "push it higher 2,3,5 are primodial", "Yes, prove it", "we have the lean mcp". Context:
`plans_2026-11-12/breathing_ladder/NOTES.md`, "The Weyl ladder of the archimedean form": without primes the archimedean form's
lowest odd eigenvalue crosses 0 at `x = 2.126`; with the prime 2 the odd sector stays positive. The certificate search is the
registered run `compute/receipts/2026-11-12_odd_prime_two_cert` (positive).

## The result

**`RH.OddPrimeTwo.oddFormM_ge_eleven_fifths`** (`OddPrimeTwoLevel.lean`, axioms `[propext, Classical.choice, Quot.sound]`):
for every odd window `g` at level `11/5` (`IsOddWindow (11/5) g`: smooth, odd, support in `[−½ log(11/5), ½ log(11/5)]`),

    (7/1000) · ∫ g² ≤ oddFormM (11/5) g,

`oddFormM x g = (1/π) ∫₀^∞ S_g(τ)² k(τ) dτ − 2 Σ_{n ≤ x} Λ(n) n^{−1/2} A_g(log n)` (the Weil form without its pole term,
`S_g` the sine transform, `k` the sealed `RH.Thesis.archKernel`, `A_g` the autocorrelation). At `11/5` the sum has the one term
`n = 2`. It is the conjunction of two files:

| file | what it proves |
|---|---|
| `OddPrimeTwo.lean` (`RH.OddPrimeTwo`, 34 theorems) | the reduction `oddFormM_ge_of_certificate`: any `G(τ) = τ²(k − √2 log 2 cos(τ log 2) − λ) + Σ_j (d_j + e_j τ²) cos(τ s_j) ≥ 0` on `τ > 0` with every `s_j > log(11/5)` gives `oddFormM (11/5) g ≥ λ ∫ g²`. Through the even antiderivative `h` of `g` (`isWindow_anti`), `S_g = −τ C_h`, the polarization `τ²C_h² = ½(C_h² + C_{h″}² − C_{h+h″}²)`, the odd autocorrelation's spectral form `A_{h′}(t) = (1/π)∫τ²C_h² cos(τt)` (`autocorr_deriv_spectral`), and the far cosines vanishing (`autocorr_deriv_far`) |
| `check/` (`RH.OddPrimeTwo.Check`, see `check/NOTES.md`) | `oddCert_nonneg : ∀ τ > 0, 0 ≤ oddCertG τ` for the rational certificate (29 frequencies, `λ = 7/1000`), by 324 pieces of `[0, 76]` checked by `decide +kernel` and a tail bound on `τ ≥ 76`; `certS_far` |
| `OddPrimeTwoLevel.lean` | the two joined: `oddFormM_ge_of_certificate` applied to the certificate |

## Build

`test.sh` compiles `OddPrimeTwo.lean` (also a row of `scripts/intake_modules.tsv`); `check/build_all.sh` builds the certificate
modules into `.lake/intake_build_oddcheck/` (about 9 minutes, at most 3 Lean processes); `test_level.sh` then compiles
`OddPrimeTwoLevel.lean` with `.lake/intake_build` and `.lake/intake_build_oddcheck` on the search path, writing
`OddPrimeTwoLevel.out`.

## What it is not

The door's odd sector includes the pole term; `oddFormM` does not. The theorem is one level, not a family (an odd window at a
level `x ≤ 11/5` is one at `11/5` with the same form, since `A_g(log n) = 0` for `log n ≥ log x`; that step is not stated in Lean). The matrix form of the same sector at `ζ` level 2 is
`plans_2026-11-12/door_h3_level_two/` (`RH.DoorH3.oddBound_two`).
