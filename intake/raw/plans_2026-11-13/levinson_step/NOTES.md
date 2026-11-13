# The widening step in Levinson's form: the Weil form as a stationary form

Tom 2026-11-13: "Yes, do that" (to: write up the entropy run, then take that Levinson form into Lean), "okay so we should ave
more now with yangg mills". Context: hint H97 and its run `compute/receipts/2026-11-04_weil_levinson` (written up the same day);
`plans_2026-11-03/door_widen/` NOTES R2 and ATTEMPTS #13 ("Krein extension / Schur-parameter flow … stuck at formalisation …
nothing in the repo"); `plans_2026-11-03/screw/`; `plans_2026-11-11/ym_positivity/`.

## What is in the file

`LevinsonStep.lean`, namespace `RH.LevinsonStep`, compiled by `test.sh` (`LevinsonStep.out`: no errors, no warnings, every
theorem printed has `[propext, Classical.choice, Quot.sound]`); a row of `scripts/intake_modules.tsv`.

**The object.** `IsBump a b u`: `u` smooth, zero outside `[a, b]`, not required to be even. The stationary Weil form

    weilS u = 2 M₊(u) M₋(u) + (1/π) ∫₀^∞ (C_u(τ)² + S_u(τ)²) k(τ) dτ − 2 Σ_n Λ(n) n^{−1/2} A_u(log n),

`M_± = ∫ u e^{±w/2}` (`poleP`, the sealed `poleMoment`), `C_u`, `S_u` the cosine and sine transforms, `k` the sealed `archKernel`,
`A_u` the sealed `autocorr`, the comb over every `n` (`combS`; a finite sum on every `IsBump`, `combS_eq_sum`).

| theorem | statement |
|---|---|
| `weilS_shift` | `weilS (u(· − t)) = weilS u`: translation invariant |
| `weilS_neg` | invariant under `w ↦ −w` |
| `weilS_eq_weilForm` | on an even window of level `x` it is the sealed `weilForm x` |
| `weilS_quad`, `weilS_add_smul` | quadratic along every line: `W(u + t v) = W(u) + 2t B(u, v) + t² W(v)`, `B = weilSB` the polar pairing (integrability of the archimedean term through the even part, a window, and the even antiderivative of the odd part, `OddPrimeTwo`'s `isWindow_anti`, `integrableOn_tau_sq`) |
| `weilS_sector` | `W(u) = W(u_even) + W(u_odd)` for `u` supported in `[−c, c]` |
| `statPos_of_sectors` | `StatPos (log x)` from the even positivity `∀ g, IsWindow x g → 0 ≤ weilForm x g` and `OddPos x` |
| **`statPos_iff_cross`** | **Levinson's step.** For `L ≤ L' < 2L` and `StatPos L`: `StatPos L' ↔ Cross L L'` |
| `stability_of_statPos` | `StatPos` at every length gives the sealed `StabilityHypothesis` |
| `riemannHypothesis_of_cross` | `StatPos (log m)` (`m ≥ 2`) and `Cross (log n) (log (n + 1))` for every `n ≥ m` give RH |
| **`riemannHypothesis_of_oddPos_three_of_cross`** | `OddPos 3` and `Cross (log n) (log (n + 1))` for every `n ≥ 3` give RH (the even sector at level 3 is the sealed `weilForm_nonneg_of_le_seven_halves`) |

`StatPos L`: `0 ≤ weilS u` for every `IsBump 0 L u` (by `weilS_shift`, on every interval of length `L`).
`OddPos x`: `0 ≤ weilS g` for every odd window `g` of level `x`; there `weilS g = −2 M₊(g)² + (1/π)∫ S_g² k − 2 Σ Λ(n) n^{−1/2} A_g(log n)`,
the odd-sector form with its pole term, which is negative there (not stated in Lean as an identity with `oddFormM`).
`Cross L L'`: `B(u, v)² ≤ W(u) W(v)` for every `u` supported in `[0, L]` and `v` supported in `[L' − L, L']`.

## The step, in words

A function supported in `[0, L']` is a sum `u + v` with `u` supported in `[0, L]` and `v` in `[L' − L, L']` (a smooth cutoff in
the overlap, which is why `L' < 2L` is needed). The form is nonnegative on `u` by the level-`L` hypothesis and on `v` by the same
hypothesis and translation invariance. So positivity at `L'` is exactly the Cauchy–Schwarz inequality between the two copies. In
the sealed even-window formulation the level hypothesis is used once, on the centred copy, and the new directions are an edge
shell (`door_widen` ATTEMPTS #8); here it is used twice and what is left is one cross pairing, which reads the kernel only at
lags the level-`L` hypothesis does not constrain together with the overlap. In Levinson's recursion this is `|γ_k| ≤ 1`.

## What the run says about the two sectors (receipt `2026-11-04_weil_levinson`, RESULTS "Reading" 3)

`γ_k < 1` is the even sector, `γ_k > −1` the odd sector. The comb × 1.01 is lost in the even sector with the odd sector still
positive; the comb × 0.99 and the missing prime 5 are lost in the odd sector with the even sector still positive. The sealed live
path (`widen_core_ge_three`) is the even sector alone; the odd sector appears in this door as `OddPos 3` and inside `Cross`.

## Open inputs (the attack points)

1. `Cross (log n) (log (n + 1))` for every `n ≥ 3`. Given the step below it, it is equivalent to stationary positivity at
   `log (n + 1)` (`statPos_iff_cross`), so it is the widening step for both sectors: RH-strength, the same as the leaf.
2. `OddPos 3` (or `OddPos 2` with `riemannHypothesis_of_cross` at `m = 2`): the odd sector at one level with its negative pole
   term. Not in Lean. Checked 2026-11-13 (Tom: "Yes, prove it"), no proof written:
   * `RH.DoorH3.oddBound_two` (`plans_2026-11-12/door_h3_level_two/`) is the statement wanted at level 2, pole included, margin
     `0.0489`, but for coefficient vectors of the door's trigonometric modes on `[0, log 2]` (`OddBound`, `qWeil 2`), not for
     smooth windows. Its proof reads the vector only through its function (`fV`, `hOdd`) and that function's period-`2L` Fourier
     coefficients (`coef`); `hasSum_convStar_self`, `hasSum_conj_mul_fourierCoeffOn`, `cs_bound`, `gram` and the numeric bounds
     (`Bounds.lean`, the certificate) are already stated for general functions; `coef`, `phiV`, `hasSum_phiV`, `hasSum_coef`,
     `levy_ge`, `hasSum_pole`, `form_two_ge`, the odd lemmas of `OddSector.lean` and the final assembly are stated for vectors.
     So `OddPos 2` needs those restated for a bounded function supported in `[0, L]` and odd about `L/2` (about 500 lines), and
     the Lévy form of the archimedean term for odd windows (from the sealed even one through the even antiderivative, as
     `autocorr_polar` does for the autocorrelation). No corollary.
   * `plans_2026-11-12/odd_prime_two/` (the odd sector without its pole term, margin `7/1000` at `11/5`, hence at level 2, where
     the prime-2 term vanishes; that restriction is not stated in Lean): the pole term is at most `2(sinh a − a)∫g²` by
     Cauchy–Schwarz, sharp, `= 0.01396 ∫g²` at level 2 (`a = ½ log 2`) and `0.0206 ∫g²` at `11/5`. The margin does not cover it;
     a certificate with margin above `0.014` at level 2, or one with the pole term inside it, would be a new registered search
     and a changed checker.
   * From the sealed even sector alone, by hand: for odd `g`, `g − g(· − r)` is even about `r/2`, so even positivity at the larger
     level gives `W(g) ≥ B(g, g(· − r))`, not `W(g) ≥ 0`. The two sectors are separate constraints at each level (as the run
     shows).

Not proved here: that RH implies `StatPos` (Weil's criterion on functions that are not even; the sealed criterion is on even
windows), so the door's hypotheses are not shown equivalent to RH in Lean.

## The Yang–Mills submission against this step (read, not wired)

`yangmills_ym/…/YM/OS/Flow.lean` (`symmetrical`, `enough`, `contract`), read end to end: on the Hilbert space of a
reflection-positive kernel the time translations `T_t` satisfy `⟨T_t p, T_u q⟩ = ⟨p, T_{t+u} q⟩` and have bounded orbits, and then
`‖T_t p‖² = ⟨p, T_{2t} p⟩ ≤ ‖p‖ · sup_s ‖T_s p‖` gives `‖T_t p‖ ≤ ‖p‖`: a contraction from positivity on a translation-invariant
half-space plus a bound. `Cross` is also a contraction between two copies exchanged by a symmetry (the reflection about the
midpoint of `[0, L']`). What the argument needs and the Weil form does not supply:
* a domain that is positive and invariant under the translations. Here positivity is known on a window of length `L`, which
  translation moves; on all lengths it is RH;
* the Weil form's reflected pairing `W(θu, v)` is not positive (`W(θu, u) = ¼[W(u + θu) − W(u − θu)]`, the even form minus the
  odd form), so the half-line with the reflected form is not the positive domain either (as `door_cascade` found: the
  reflection is the grading);
* the bound: `W(u, u(· − t))` bounded in `t` is the prime number theorem's error term at RH strength (the pole's `e^{t/2}` is
  cancelled by the primes near `e^t`; classical, by the explicit formula, not in Lean).
The same doubling works for the symmetrised translations `C_s = ½(τ_s + τ_{−s})` (the Hecke operators on windows, multiplier
`cos(γ s)`), since `C_s² = ½(C_{2s} + 1)`: on a positive invariant domain bounded orbits give `‖C_s‖ ≤ 1`. Not written in Lean:
there is no domain to apply it to. The positivity calculus (`NNKernel`, Kolmogorov) applies to `weilSB` once `StatPos` holds; the
kernel statement (`StatPos L ↔ NNKernel` on `IsBump 0 L`) is not written (it needs the Gram form of `weilS_quad` for finite sums).

## Not done

The discrete (Toeplitz) recursion itself (prediction errors `E_k`, reflection coefficients) is not in Lean: the step is stated
for whole intervals. No density statement joins B-spline spans (the run) to `StatPos`. Not frozen.
