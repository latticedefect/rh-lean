# step_domination — proposal (registered 2026-11-14, before any computation)

Tom: "you need someone to get you to all levels.. here it is", "Yes, measure it" (to: measure where the sealed level-to-level
step fails, using the determinant's kernel). Context: the sealed unit `RH.Hammer.WeilCohnElkies`: `Kx`, `Ex`, `photonK`,
`weilForm_eq_kernel_photon` (`W_x(g) = (1/π)∫ĝ²(K_x + 2Π_{log x})` for every level-`x` window), `fullLevel_succ_of_domination`
(full positivity at level `n` and, for some `ε ≤ 1` and frequencies `s_j > log(n+1)`,
`(1−ε)(K_n + 2Π_{log n})(λτ) ≤ (K_{n+1} + 2Π_{log(n+1)})(τ) + Σ d_j cos(τ s_j)` for all `τ > 0`, `λ = log(n+1)/log n`, give full
positivity at level `n+1`), `step_domination_eventually` (true for large `τ` when `ε > 0`); intake
`RH.Sections.Ex_eq_archKernel_sub_logDeriv` (`Ex` is the Grassmann determinant's kernel).

## What the record already has on this step (read 2026-11-14)
* Sealed `RH.Hammer.WidenEps`: for the kernel without the photon term the dilation comparison fails at `τ = 0` for every `λ` and
  every `ε ≥ 0` when `n+1` is a prime power (`kernel_ineq_fails_at_zero`) and holds for large `τ` when `ε > 0`
  (`kernel_ineq_eventually_eps`).
* `2026-11-01_widen_budget` (NEG): the energy budget of the step `n → n+1` of the photon-free form, `n = 2 … 40`, as a form
  (minimal eigenvalues, the ground state's split); four candidate inequalities that would imply the step, none held.
* `2026-11-07_rung_two_magic` (negative): no finite certificate `K₂ + far cosines + c·Π ≥ ε` found by linear programming.
* `2026-11-11_qi_four_magic` (inconclusive), `qi_four_magicW`, `2026-11-12_qi_five_magicW` (positive), `qi_six_magicW`
  (inconclusive): certificates for the `ℚ(i)` form at single levels.
* `2026-11-08_dedekind_gaussian_ladder` (inconclusive): the levels' minimal eigenvalues, `ζ` converged at level 3 only.
No run has evaluated the inequality of `fullLevel_succ_of_domination` (with the photon term on both sides), pointwise or with
far terms.

## The question
For the full kernels `F_x = K_x + 2Π_{log x}` and their determinant form `F_x^E = E_x + 2Π_{log x}`: where in `τ`, and by how
much, does `Δ_n(τ; ε) = F_{n+1}(τ) − (1−ε)F_n(λ_n τ)` fail to be nonnegative, and how much of the failure do frequencies beyond
`log(n+1)` repair?

## Objects (fixed before the run)
* `archKernel τ = Re ψ(¼ + iτ/2) − log π`; `Π_L(τ) = ∫_{−L}^{L} cosh(t/2) cos(τt) dt`;
  `K_x(τ) = archKernel τ − 2Σ_{m≤x} Λ(m) m^{−1/2} cos(τ log m)`;
  `E_x(τ) = archKernel τ + Σ_{p≤x} log p·(1 − P_{p^{−1/2}}(τ log p))`, `P_r(θ) = (1−r²)/(1 − 2r cos θ + r²)`.
* `Δ_n^K`, `Δ_n^E` as above with `F^K`, `F^E`; `n = 2, …, 12`; `ε ∈ {1, 1/2, 1/10}` (`ε = 1` is the level-`(n+1)` kernel alone).
* **M1 (pointwise):** grid `τ = 0.002·k`, `0 < τ ≤ 400`. Reported per `(n, ε)` and kernel: the fraction of the grid with
  `Δ < 0`, the minimum and its `τ`, the largest grid `τ` with `Δ < 0`.
* **M2 (far terms):** `n ∈ {2, 3, 4}`, the three `ε`, kernel `K` (`Δ^E − Δ^K` has only frequencies beyond `log(n+1)`, so the
  optimum is the same). Linear program: maximise `t` subject to `Δ_n^K(τ_i; ε) + Σ_j d_j cos(τ_i s_j) ≥ t` on
  `τ_i = 0.01·i`, `0 < τ_i ≤ 120`, with `s_j = log(n+1) + 0.02·j`, `j = 1 … 400`, `|d_j| ≤ 200` (HiGHS). Reported: the optimum
  `t*`, the minimum of the repaired function on the grid of step `0.001` on `(0, 120]`, and its minimum on `(120, 400]`.
  By duality the true optimum (all far frequencies, all `τ`) is the least value of
  `[W_{n+1}(g) − (1−ε) W_n(g stretched)]/‖g‖²` over level-`(n+1)` windows; at `ε = 1` it is the level's least eigenvalue.

## Hypotheses and decision rules
* **H1:** for every `n` and every `ε` tested, `Δ_n^K < 0` on a positive fraction of the grid (the step fails pointwise without
  far terms). Registered expectation: yes at every `(n, ε)`.
* **H2:** the determinant form is not better pointwise: at a majority of the 33 cases the minimum of `Δ^E` is below that of
  `Δ^K`. Registered expectation: yes (whole local factors add the higher powers in phase).
* **H3:** `n = 2`, `ε = 1` (level 3, where full positivity is a sealed theorem): the linear program finds `t* ≥ −10⁻⁶`
  (a far completion exists on the grid). Registered expectation: yes, with `t*` at most of the order of `10⁻³`.
* VERDICT: POS if for some `n ≥ 3` and some `ε` the repaired function has minimum `≥ 10⁻³` on the fine grid and on the tail
  (a candidate certificate for an open level); NEG if there is no such case and H1 holds; INCONCLUSIVE if a control fails.
  Registered expectation: NEG.

## Controls
* **C1:** `Π_L(τ)` in closed form against quadrature, and `archKernel` against mpmath, at 12 points: `10⁻¹⁰`.
* **C2:** the sealed `chebyshev_slice` at `x = 3, 7, 12`: `K_x(0) + 2Π_{log x}(0) = k(0) − 2(Σ_{m≤x}Λ(m)/√m − 2(√x − 1/√x))`: `10⁻¹²`.
* **C3:** `E_x − K_x = −2Σ_{p≤x}Σ_{k: p^k > x} log p·p^{−k/2} cos(kτ log p)` (far frequencies only) at 10 points, `x = 5, 12`: `10⁻¹⁰`.
* **C4:** the sealed `weilForm_eq_kernel_photon` at level 3 on two explicit windows (`(1 − (2w/L)²)³` and `cos²(πw/L)`): the form
  from its definition against `(1/π)∫ĝ²F_3^K`: `10⁻⁶`, and both values nonnegative.
* **C5:** the linear program on a planted case, `f(τ) = 1 − cos(τ s₀)`, `s₀ = log 3 + 0.4` in the dictionary: `t* = 1` to `10⁻⁶`.
* **C6:** M1 at step `0.001` for `n = 2, 12`, `ε = 1/2`: the negative fraction changes by less than `10⁻³`.

## Disclosure
Read before this registration: the sealed statements named above and the index rows of the runs listed. Nothing has been
computed for this test. By hand: `k(0) = ψ(¼) − log π ≈ −5.37`, so every full kernel is negative near `τ = 0`
(`chebyshev_slice`); for `ε > 0` the difference is eventually positive because `ε·archKernel` grows like `ε log τ` while the
combs are bounded by about `4√n`, so the last failure is expected far beyond `τ = 400` for small `ε`; at `ε = 1` the true
optimum of M2 is the level's least eigenvalue (level 4: about `10⁻⁷` on photon-free windows by `widen_budget`), below what a
double-precision linear program resolves.

## Amendment 1 (2026-11-14, before the run; nothing has been computed at registered values)
A smoke run of the script at `n = 20`, `ε = 0.3` (not registered values) showed that M2 as registered is ill-posed. On a
bounded range of `τ` the cosines of frequency beyond `log(n+1)` are dense in the continuous functions (a measure on a bounded
interval whose cosine transform vanishes beyond `log(n+1)` is zero, the transform being entire), so the linear program's
optimum is set by its coefficient bound: 311 of the 400 coefficients sat at the bound and the repaired function was
`−2.9·10⁴` just outside the grid. M2, H3, C5 and the POS rule are withdrawn and replaced, before any registered value is
computed. M1, H1, H2 and C1–C4, C6 stand.

* **M2′ (the step as a form).** Far terms can repair `Δ_n(·; ε)` for all `τ > 0` exactly when the form
  `g ↦ (1/π)∫ĝ(τ)² Δ_n(τ; ε) dτ = W_{n+1}(g) − (1−ε)·W̃_n(g)` is nonnegative on level-`(n+1)` windows, where
  `W̃_n(g) = (1/π)∫ĝ(τ)² F_n(λτ) dτ` is the level-`n` form of the stretched window. Basis of level-`(n+1)` windows:
  `g_k(w) = cos(2πkw/L)·(1 − (2w/L)²)²`, `L = log(n+1)`, `k = 0 … N−1`, `N = 24` and `36`. Matrices `A = (W_{n+1}(g_i, g_j))`,
  `B = (W̃_n(g_i, g_j))` and the Gram matrix `G` from the symbol integrals on `0 ≤ τ ≤ 2000`, step `0.005`, with the
  transforms in closed form. Reported for `n = 2, 3, 4`: the least eigenvalue of `A − (1−ε)B` relative to `G` for the three
  `ε`, and `κ_n = sup{c ≥ 0 : A − cB ⪰ −10⁻⁹ G}` by bisection: the step can hold only with `1 − ε ≤ κ_n`. A negative least
  eigenvalue is a window on which the step fails whatever the far terms.
* **H3′:** at `n = 2` and `n = 3` the least eigenvalue at `ε = 1/2` is negative at both basis sizes (the step cannot hold with
  `ε ≤ 1/2`). Registered expectation: yes, with `κ_n` below `0.1`.
* **VERDICT (replaces the rule above):** POS if for `n = 3` or `n = 4` the least eigenvalue at `ε = 1/2` is `≥ 10⁻³` at both
  basis sizes (the step would be usable at an open level with half of the level below); NEG if H1 and H3′ hold; INCONCLUSIVE
  otherwise, or if a control fails. Registered expectation: NEG.
* **C5′ (replaces C5):** the Gram matrix from the symbol integral `(1/π)∫ĝ_i ĝ_j` against `∫g_i g_j dw`: `10⁻⁸` in every entry
  (`N = 36`, levels 3, 4, 5).
* **C7:** on this basis (`N = 36`) the photon-free least eigenvalue (combinations with zero pole moment) of the level-2 and
  level-3 forms against `2026-11-01_widen_budget` (`0.5470`, `9.451·10⁻⁴`): within `0.005`, and within `[9.3·10⁻⁴, 1.2·10⁻³]`;
  and the full form's least eigenvalue at level 3 is nonnegative (the sealed level).
