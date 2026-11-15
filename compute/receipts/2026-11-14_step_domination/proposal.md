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
