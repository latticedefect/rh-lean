# odd_prime_two_cert — proposal (registered 2026-11-12, before any computation)

Tom: "chase", "push it higher 2,3,5 are primordial", "Yes, prove it". Context: `intake/raw/plans_2026-11-12/breathing_ladder/NOTES.md`,
"The Weyl ladder of the archimedean form". Without primes the archimedean form's lowest odd eigenvalue crosses 0 at `x = 2.126`; with
the prime 2 the odd sector stays positive (exploratory: 0.0326 at `x = 2.2`, `J = 24`). The target is a kernel-checked proof that the
prime 2 alone makes the odd sector positive at level `x = 11/5`, by a dual certificate as for `ℚ(i)` levels 4 and 5. This run searches for
the certificate. It proves nothing by itself.

## The form and the reduction (to be proved in Lean)
For an odd window `g` (smooth, odd, support in `[−a, a]`, `a = ½ log x`), the form without its pole term is
`M(g) = (1/π) ∫₀^∞ S_g(τ)² k(τ) dτ − 2 Σ_{n≤x} Λ(n) n^{−1/2} A_g(log n)`, `S_g(τ) = ∫ g(w) sin(τw) dw`, `k = archKernel`.
Every odd window is `g = h′` with `h` an even window at the same level (`h(w) = ∫_{−a}^{w} g`), and then `S_g = −τ C_h` (`C_h` the
cosine transform), `A_g(t) = (1/π)∫₀^∞ τ² C_h² cos(τt) dτ`, `∫ g² = (1/π)∫₀^∞ τ² C_h²`. At `x = 11/5` the only prime power inside the
window is 2, so `M(g) − λ ∫ g² = (1/π) ∫₀^∞ C_h(τ)² τ² (K₂(τ) − λ) dτ` with `K₂(τ) = k(τ) − √2 log 2 · cos(τ log 2)`. Far cosines are
invisible: `∫ C_h² cos(τs) = π A_h(s) = 0` and `∫ τ² C_h² cos(τs) = π A_g(s) = 0` for `s > log x`. So a certificate

`G(τ) = τ² (K₂(τ) − λ) + Σ_j (d_j + e_j τ²) cos(τ s_j) ≥ 0` for all `τ > 0`, `s_j > log(11/5)`,

gives `M(g) ≥ λ ∫ g²` on every odd window at level `11/5` (hence at every level `≤ 11/5`).

## Objects (fixed before the run)
* `k(τ) = Re ψ(¼ + iτ/2) − log π` (mpmath, 30 digits, tabulated); `s_j = log(11/5) + δ j`, `j = 1 … J`.
* LP (scipy HiGHS): maximise `λ` subject to `G(τ_i) ≥ 0` on the grid `τ_i ∈ (0, 60]` (step 0.005 on `(0, 2]`, 0.01 on `(2, 10]`, 0.05 on
  `(10, 60]`), `|d_j| ≤ D`, `|e_j| ≤ D_e`, and the tail condition `τ² (k(60) − √2 log 2 − λ − Σ|e_j|) − Σ|d_j| ≥ 0` at `τ = 60` (with
  `k` increasing beyond 60 this gives `G ≥ 0` on `[60, ∞)`).
* Grid of runs: `J ∈ {4, 8, 16, 32}`, `δ ∈ {0.02, 0.05, 0.1, 0.2}`, `D ∈ {10, 100, 1000}`, `D_e ∈ {0, 1}`.
* The best LP certificate is sparsified (drop `|d_j|, |e_j| < 10⁻⁶ D`, re-solve), rounded to rationals with 6 decimals in `d, e, s`, and
  checked on a fine grid (step 0.0005 on `(0, 20]`) for `min G/τ² ` and `G(0⁺)` behaviour (`G(0) = Σ d_j ≥ 0`).

## Disclosure
Seen before: the exploratory odd-sector minima of `M` (`J = 24`): 0.0326 at `x = 2.2`, 0.0201 at 2.5, 0.0151 at 3; the archimedean-only odd
minimum −0.045 at 2.2. The `ℚ(i)` certificate searches `2026-11-11_qi_four_magicW`, `2026-11-12_qi_five_magicW` (positive) and
`2026-11-12_qi_six_magicW` (inconclusive: a dip of the kernel at `τ ≈ 27.3` damped by the weight `(τ² + ¼)²`). Here the weight is `τ²`
and `K₂ < 0` is possible only for `k(τ) < √2 log 2`, i.e. `τ < 2π e^{0.980} ≈ 16.7`.

## HYPOTHESIS
H: some LP of the grid reaches `λ > 0`, and the rationalised sparse certificate keeps `min_{τ ∈ (0, 20]} G(τ)/τ² ≥ λ/2 > 0` on the fine
grid with `G(0) = Σ d_j ≥ 0`.

## WHAT WOULD REFUTE IT
R: every LP of the grid has `λ ≤ 0`.

## Verdict rule
Positive if H holds and C1, C2 pass; negative if R holds and C1, C2 pass; inconclusive otherwise.

## Controls
* C1: `k(τ)` from mpmath against `archKernel`'s series (`k(0) = −(γ + log π + log 8) + π/2`… as tabulated in the repo's `ArchEnclosure`,
  i.e. `Re ψ(¼) − log π`) at `τ = 0`: `Re ψ(¼) − log π` to `10⁻²⁰`; and at `τ = 1, 5, 20` against a direct `mpmath.digamma` evaluation.
* C2: the invisibility identity checked numerically on one explicit odd window (`g(w) = w (a² − w²)³` on `[−a, a]`, `a = ½ log(11/5)`):
  `∫ C_h² cos(τ s)` and `∫ τ² C_h² cos(τ s)` for `s = log(11/5) + 0.05` below `10⁻⁸` relative to `∫ C_h²`, and the reduction
  `M(g) = (1/π) ∫ C_h² τ² K₂` against the direct w-space value of `M(g)` (`widen_budget` formula) to `10⁻⁶` relative.

## NODES
None in the DAG. Context: the sealed `RH.Thesis.LevyEnergy.autocorr_eq_spectral_real`, `RH.Hammer.WeilCohnElkies.spectral_cossum_far`,
`RH.Thesis.CC.cosTransform_Q`; the intended Lean result in `intake/raw/plans_2026-11-12/odd_prime_two/`.
