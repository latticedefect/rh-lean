# dedekind_gaussian — the Dedekind ζ of ℚ(i) as a second route beside `widen_core` (2026-11-08)

Tom: "well widen path sort of suck we shoul dhave multiple paths otherwise we get tunnel vission", "I would take this paper a bit
more sersiouly", "Dedekind ζ(ℚ(i)) route". Source: De Clerck–Hartnoll–Yang, "Wheeler-DeWitt wavefunctions for 5d BKL dynamics,
automorphic L-functions and complex primon gases" (arXiv:2507.08788, JHEP 11 (2025) 160), §5.3 (105)–(111): the "simplest complex
primon gas" is the Dedekind ζ, `ζ_{ℤ[i]}(s) = ζ(s) · L(s, χ₋₄)` (in the `n^{−s}` normalisation; the paper's `|μ|^{−s}` is `s ↦ s/2`).
Lean: `DedekindGaussian.lean` (13 theorems, standard axioms, no `sorry`; `DedekindGaussian.out` its output).
Compile: `lake env lean intake/raw/plans_2026-11-08/dedekind_gaussian/DedekindGaussian.lean`.

## The route
Every zero of `ζ` is a zero of `ζ_{ℚ(i)}` (`L(·, χ₋₄)` is entire), so `ζ_{ℚ(i)}` zero-free on `Re s > ½` gives RH
(`riemannHypothesis_of_dedekindGaussian_ne_zero`, through the sealed `RH.riemann_hypothesis_of_zeta_ne_zero`;
`LFunction_chiC_one_ne_zero`: the hypothesis is not false at `s = 1`). The route runs the live path's machinery on `ζ_{ℚ(i)}`:
- `weilFormChi x g`: the Weil form of `L(·, χ₋₄)` in the normalisation of `RH.Thesis.weilForm`: archimedean kernel of the odd
  character of conductor 4, `k_χ = RH.LPMargin.archOdd + log 4` (the repo's odd-sector kernel `Re ψ(¾ + iτ/2) − log π`, already split
  from `ζ`'s by the sealed `RH.LPMargin.arch_split`); twisted comb `Σ_{n≤x} Λ(n)χ₋₄(n)n^{−1/2}A_g(log n)`; no pole.
- `archKernelChi_sub_archKernel`: `k_χ − k = π sech(πτ) + log 4 > 0`. From `digamma_sub_digamma_one_sub` (the reflection
  `ψ(z) − ψ(1 − z) = −π cot(πz)` off the integers, the logarithmic derivative of Mathlib's `Gamma_mul_Gamma_one_sub`, the method of the
  sealed `RH.Plans.DigammaFix.DigammaQuarter.digamma_one_quarter_sub_three_quarters` at a general point), the vendored
  `Zeta23.digamma_conj`, and `re_cot_quarter` (`Re cot(π/4 + iy) = 1/cosh 2y`); `re_digamma_three_quarters_sub_one_quarter` is the
  real-part identity.
- `weilFormK = weilForm + weilFormChi`; `PFLevelK x` (photon-free positivity at level `x`, the analogue of `PFLevel`).
- `weightK_nonneg`, `primeComb_add_primeCombChi`: the `ℚ(i)` comb has weights `Λ(n)(1 + χ₋₄(n)) ≥ 0` (split primes doubled, inert
  odd powers removed, 2 once).
- `primeCombChi_three`, `weilFormK_three`: at level 3 the twisted comb reads nothing (`Λ(1) = 0`, `χ₋₄(2) = 0`, `A_g(log 3) = 0` by the
  sealed `RH.Stitch.B2.autocorr_endpoint_zero`), so `weilFormK 3 g = weilForm 3 g + arch_χ(g)`.

## Not built
- The door `PFLevelK x` for all `x` ⇒ `ζ_{ℚ(i)}` zero-free on `Re s > ½`: it needs the explicit formula of `L(·, χ₋₄)` in the
  form the sealed `zeta_ne_zero_of_photonFree` uses for `ζ`. This is the large piece.
- The `ℚ(i)` analogue of `widen_core` (`PFLevelK n ⇒ PFLevelK (n + 1)`). RH for `ζ_{ℚ(i)}` is stronger than RH, so the route is at
  least as hard overall; what can differ is the conditioning of its steps (below).

## Level 3
With `archKernelChi_sub_archKernel`, `arch_χ = arch + log 4 · ‖g‖² + ∫₀^∞ ĝ² sech(πτ)`, and on pole-free level-3 windows
`arch = W_3 + √2 log 2 · A_g(log 2)`. So `W^K_3 = 2W_3 + √2 log 2 · A_g(log 2) + log 4 ‖g‖² + ∫ĝ² sech(πτ) ≥ (2λ(3) + log 4 − √2 log 2)‖g‖²
≈ 0.408 ‖g‖²` (Cauchy–Schwarz `|A_g(log 2)| ≤ ‖g‖²`; the integrated form of the kernel identity is not in Lean), against `λ(3) = 9.45e−4`
for `ζ`. In particular `PFLevel 3 ⇒ PFLevelK 3`.

## The experiment
`compute/receipts/2026-11-08_dedekind_gaussian_ladder/` (registered in c3e455a2 before any computation). Registered verdict:
inconclusive, because the rule gated on `ζ`'s own `λ(x)` being converged and `ζ`'s is converged only at level 3. Every control passed.
The pole-free `ℚ(i)` minima, converged in `J` to ≤ 5e−4 at levels 3–8 and 10: `λ^K = 1.51, 1.44, 1.18, 0.37, 0.092, 0.022, 5.5e−3, 1.8e−3,
6.5e−4, 1.7e−4` at `x = 3 … 12`, against `ζ`'s `9.5e−4, 9.9e−8, 3.1e−12, 8.2e−17, 1.1e−21, 1.4e−26, …`. By Rayleigh–Ritz monotonicity the
true ratio is at least `1.6e3` at level 3 and `1.5e7` at level 4. The `ℚ(i)` ladder loses a factor 1–4 per level, `ζ`'s about 1e5.
A certificate for `PFLevelK x` at fixed `x` therefore has orders of magnitude more room than `level_three_block`'s `PFLevel 3`.

## The transfer step
`compute/receipts/2026-11-08_dedekind_transfer/` (registered in 0b177a27; VERDICT negative, narrow): `widen_budget`'s K2 is refuted for the
`ℚ(i)` form at every step 2 … 11; K3 (gap absorption, `W_{n+1}(g) ≥ W_n(Π_n g) − λK(n)‖Π_n g‖²`) holds at steps 2, 3, 4 (margins 1.13,
0.65, 0.35; refuted for `ζ` at every step) and fails from step 5, where the split prime 5 enters with weight 2. So the two `widen_budget`
inequalities do not carry the `ℚ(i)` ladder past level 5; other transfer arguments are untested.
