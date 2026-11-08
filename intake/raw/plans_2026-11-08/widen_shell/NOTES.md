# widen_shell: the shell that each level step adds, and `widen_core` as one cross-term inequality — 2026-11-08

Tom: "what can we do with that yeah widen core", "Yes, build both". Intake only: nothing here is in `Theorems/`,
`dag/nodes.yaml` or the lock. `WidenShell.lean` (62 theorems; `lake env lean`, no errors or warnings; `#print axioms` `[propext, Classical.choice,
Quot.sound]` for every headline theorem). Built on the frozen `RH.Bet.archKernel_ge_log`, `RH.Bet.archKernel_ge_zero_val`,
`RH.Bet.integrableOn_sq_arch`, `RH.Thesis.Base.plancherel_window`, `RH.Thesis.CC.integrable_cosTransform_sq`,
`RH.Thesis.CC.integrable_mul_cont`, `RH.ArchEnclosure.continuous_archKernel`. The polarisation block (`cross`, `weilB`,
`weilForm_add` and its lemmas) is copied from `null_window/NullWindow.lean` at commit `b0099cea`.

## The idea

`widen_core` (the one open statement on the live path) asks: `W_n ≥ 0` on photon-free windows of level `n` implies
`W_n ≥ 0` on photon-free windows of level `n + 1`. The new support is a shell, `log(n − ½)/2 ≤ |w| ≤ log(n + 1)/2`, of
log-width `ω_n ≈ 3/(4n)`. Two facts about a window `e` living in that shell:

1. Its autocorrelation `A_e(u)` vanishes for `R − r < u < 2r`, so the prime comb `Σ_{m ≤ n} Λ(m) m^{-1/2} A_e(log m)` meets
   only `m = n`: the prime cost is `Λ(n)/√n ∫ e²`, not the `2 Σ_{m ≤ n} Λ(m)/√m ≈ 4√n` of the global bound.
2. Its support has measure `2ω_n`, so `(∫|e|)² ≤ 2ω_n ∫ e²`, and the energy below a cutoff `T` is at most `2ω_n T ∫ e²`;
   above `T` the archimedean kernel is at least `−5.39 + ½ log(T/2)`.

With `T = 2/(2ω ℓ)`, `ℓ = log(1/(2ω))`, this gives `W_n(e) ≥ c_n ∫ e²`, `c_n = ½(ℓ_n − log ℓ_n) − 5.39 − 1/π − 2Λ(n)/√n`,
which grows like `½ log n` and is positive for `n ≥ 10¹⁰` (proved; the bound itself turns positive near `2·10⁶`).

Every photon-free level-`(n+1)` window splits as `a + e`, `a` a photon-free level-`n` window and `e` a shell window
(a smooth cutoff, and a photon-carrying bump inside the overlap to move the pole moment). With
`W(a + te) = W(a) + 2t B(a, e) + t² W(e)`, `W(a) ≥ 0` (`PFLevel n`) and `W(e) ≥ 0` (the shell), positivity at level `n + 1`
is exactly `B_n(a, e)² ≤ W_n(a) W_n(e)` for all such pairs.

## Proved

- `primeComb_shell`, `autocorr_shell_eq_zero`, `autocorr_abs_le`: the prime side of a shell window is one term.
- `sq_integral_abs_le_shell` (via `sq_setIntegral_abs_le`), `low_le`, `arch_lower`: the archimedean side above and below
  the cutoff.
- `weilForm_shell` (any cutoff `T ≥ 2`) and `weilForm_shell_margin` (the explicit margin).
- `shell_pos`, `shell_nonneg`: for `n ≥ 10¹⁰`, `W_n(e) ≥ c_n ∫ e²` on every shell window at step `n`; `shellMargin_pos`.
- `shell_split`: the decomposition `g = a + e`.
- `crossBound_of_posAt`, `posAt_of_crossBound_split`, `posAt_succ_iff_crossBound_of_shell` (`2 ≤ n`, shell positivity as
  a hypothesis), `posAt_succ_iff_crossBound` (`n ≥ 10¹⁰`, unconditional given `PFLevel n`), `crossBound_of_relative`
  (`B² ≤ c_n W(a) ∫ e²` suffices), `widen_core_of_crossBound` (the shape of `widen_core`, with `CrossBound n` as input).

## What this does not do

`posAt_succ_iff_crossBound` is an equivalence, so `CrossBound n` is as strong as the step itself, and the step for all
`n` is RH (`widen_core_iff`). What is removed is the two self-terms; what is left is the coupling of the new shell to the
old interior. At a null vector `g*` of the critical level (`null_window`, `W(g*) = 0`) the inequality forces
`B(g*, e) = 0` on every shell: the Euler–Lagrange equation must hold one shell further out, and `shell_pos` bounds how far
`W` can drop when it does not, `W(g* + te) ≥ −B(g*, e)²/(c_n ∫ e²)`. For `2 ≤ n < 10¹⁰` the shell's positivity is not
proved here (the constant `5.39` of `archKernel_ge_zero_val` is too crude below about `2·10⁶`).
