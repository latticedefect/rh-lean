# The odd sector at level 3 (2026-11-16)

Tom: "Yes, build it" (to: the Lean certificate for the odd sector at level 3 that the run `2026-11-16_odd_three_sizing` sized).
The aim: `OddBound 3 c` for some `c > 0` (the door's form `qWeil 3` on odd vectors), then `RH.LevinsonStep.OddPos 3` through
the stationary form, then the sealed door `RH.LevinsonStep.riemannHypothesis_of_oddPos_three_of_cross` gives RH from
`Cross (log n) (log (n + 1))` for `n ≥ 3` (the route's open input today is `n ≥ 2`, `RH.OddSectorTwo.riemannHypothesis_of_cross_two`).

## The design (from the run and the level-2 proof `plans_2026-11-12/door_h3_level_two/`)
1. **The diagonal form** (`ThreeForm.lean`, done): `form_three`, `form_three_ge`: at `L = log 3` the comb is the prime 2 alone,
   `v·Q_N v ≥ 4L Σ_k ‖f̂_k‖² (c₀ + ω_k/2 + π_k + ρ_k)` with `ρ_k ≤ −(log 2/√2) cos(πk log 2/L)`.
2. **The diagonal entries exactly.** The level-2 bounds on `W_k` (`levyW ≥ 1/y + ½ − y/24 − y²/16`) drop terms of order `10⁻²`
   at `y = log 3`; the margin is `3·10⁻⁶`. Instead, with `levyW = 2 Σ_m e^{−a_m y}`, `a_m = 2m + ½`, and the kernel's series
   (`hasSum_termK`, `termK m τ = 1/A_m − A_m/(A_m² + (τ/2)²)`, `A_m = m + ¼`), `2∫₀ᴸ e^{−a y}(1 − cos ωy) = termK m ω −
   2e^{−aL}(1/a − σ a/(a² + ω²))` at `ωL = πk`, `σ = (−1)^k`, so
   `c_L + W_k/2 = ½ k(ω) + σ Σ_m e^{−a_m L} a_m/(a_m² + ω²)`, `ω = πk/L`; with `p_k = (4/√3) σ/(1 + 4ω²)` at `L = log 3`.
3. **`k(ω_k)` from below**, `k ≤ 15` (`ω_15 < 45`): the route of the sealed level-3 kernel certificate
   (`Vendor/Nov08/Lvl3FarFloor.lean`): `k(0) = −γ − π/2 − 3 log 2 − log π` (sealed closed form) with `gamma_le`, `pi_lt`,
   `log_two_mem`, `log_pi_le` (20 digits); `k(t) − k(0) = Σ termK n t`, the head `n < N` an exact rational at a rational
   `t ≤ ω_k` (`termK` increases in `τ`), the tail by the sealed `tail_enclosure` at `u = (t/2)²`, `v = 0`. For `k ≥ 16`:
   `k(ω_k) ≥ k(ω_16)` (increasing) and the prime term at its amplitude.
4. **The prime 2's cosines** `cos(πk log 2/log 3)` from above for `k ≤ 15` (`log 3` two-sided from the series of `log(1 + a⁻¹)`).
5. **The certificate.** Low modes `k = 1 … 8`, tail constants `δ_o` (odd `k ≥ 9`) and `δ_e` (even `k ≥ 10`). Some low weights
   `m_k = δ − d_k` are negative (`k = 5, 7, 8`), and dropping them loses the margin, so the level-2 `cs_bound` (positive `m_k`)
   does not apply: Bessel with a fixed rational `C ≈ Γ⁻¹` gives `∫ h² ≥ aᵀ(2C − CΓC)a` for `a_k = ∫ h ψ_k`, and the certificate
   is `λ(2C − CΓC) − diag(m) ⪰ 0`, affine in `1/π` (`Γ = L(½I + B/π)`), an exact `LDLᵀ` at both ends.
6. **Assembly**: `OddBound 3 c`.
7. **The door**: the level-3 form of `RH.OddSectorTwo.weilS_odd_two_eq` (with the prime 2's term) and `odd_diag_ge` for a
   function, giving `OddPos 3`, then `riemannHypothesis_of_oddPos_three_of_cross`.

## Status
| file | statement | state |
|---|---|---|
| `ThreeForm.lean` | `form_three`, `form_three_ge` | `test.sh`: no errors, no warnings, standard axioms |
| `DkExact.lean` | `integral_exp_one_sub_cos`, `hasSum_levyCos` (`W_k` as a series of `termK` and boundary terms), `hasSum_levyW_Ioi` (`∫_L^∞ w = Σ 2e^{−a_m L}/a_m`), **`diag_exact`**: `c_L + W_k/2 − k(πk/L)/2 = Σ_m (−1)^k e^{−a_m L} a_m/(a_m² + (πk/L)²)` for every `L > 0`, `k` | `test.sh`: no errors, no warnings, standard axioms |
| `KValues.lean` (data `gen_kvalues.py`, `kvalues_lean.txt`) | `archKernel_mono'` (`k` increases on `[0, ∞)`), `archKernel_ge_of` (`k(0) + Σ_{n<N} termK n t + tailLo ≤ k(τ)` for rational `0 ≤ t ≤ τ`), `archKernel_zero_ge` (`k(0) ≥ −γ⁺ − π⁺/2 − 3 log 2⁺ − log π⁺`, the 20-digit constants of `Lvl3FarFloor`), **`archKernel_mode_ge`**: `κ_k ≤ k(πk/log 3)` for `k = 1 … 16`, `κ_k` within `4·10⁻⁹` of the kernel (the 200-term heads by `decide +kernel`) | `test.sh`: no errors, no warnings, standard axioms (8 s) |
