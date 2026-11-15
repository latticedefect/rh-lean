# step_domination — results (run and written up 2026-11-14)

VERDICT: INCONCLUSIVE by the registered rule, because control C7 failed its tolerance (the window basis has not converged at size 36: level-2 and level-3 photon-free eigenvalues 0.5594 and 1.217·10⁻³ against the earlier 0.5470 and 9.451·10⁻⁴). H1 holds (the step's inequality fails pointwise at every `n` and `ε`); H2 holds (the determinant's kernel is lower at the minimum in 33 of 33 cases); H3′ holds (as a form the step fails at `ε = 1/2` for `n = 2, 3, 4`: least eigenvalues −0.365, −0.663, −0.831, the same to three digits at both basis sizes); `κ_2 ≈ 2·10⁻⁶`. No POS case.

Every number is in `data/results.json`; the convergence check is in `data/posthoc.json`.

## Controls
* **C1 PASS:** `Π_L` closed form against quadrature `9·10⁻¹⁶`; `archKernel` against mpmath `9·10⁻¹⁶`.
* **C2 PASS:** the sealed `chebyshev_slice` at `x = 3, 7, 12`: `5·10⁻¹⁵`.
* **C3 PASS:** `E_x − K_x` equals the series over the prime powers beyond `x` (far frequencies only): `3·10⁻¹⁴`.
* **C4 PASS:** the sealed `weilForm_eq_kernel_photon` at level 3: `(1 − (2w/L)²)³`: `2.04103·10⁻⁴` from the definition,
  `2.04106·10⁻⁴` from the symbol; `cos²(πw/L)`: `4.14393·10⁻⁴`, `4.14396·10⁻⁴`; both nonnegative, differences `3·10⁻⁹`, `4·10⁻⁹`.
* **C5′ PASS:** Gram matrix by Plancherel against the direct integral: `4·10⁻¹³`.
* **C6 PASS:** M1 at half the step: the negative fraction changes by `1.3·10⁻⁵`.
* **C7 FAIL (tolerance):** photon-free least eigenvalues on the basis at `N = 36`: level 2 `0.55937` (registered: within
  `0.005` of `0.5470`), level 3 `1.2172·10⁻³` (registered: in `[9.3·10⁻⁴, 1.2·10⁻³]`); the full form at level 3 is
  nonnegative (`8.1·10⁻⁸`). After the run (`posthoc.json`): at `N = 24, 36, 48, 72, 96` level 2 gives
  `0.5651, 0.5594, 0.5564, 0.5534, 0.5518` and level 3 gives `1.404, 1.217, 1.141, 1.068, 1.034 (·10⁻³)`. These are
  Rayleigh–Ritz values on nested bases, so they decrease to the true least eigenvalue; the distance to `0.5470` is close to
  `0.45/N` at every size. The tolerance was mine and too tight for a basis whose windows vanish to second order at the
  edges; the kernels are not in question (C1–C4).

## M1: the inequality pointwise, `0 < τ ≤ 400` (sealed kernels `K`; determinant kernel `E`)
Fraction of the grid where `Δ_n < 0`, and the minimum:

| n | ε = 1: K, E | ε = 1/2: K, E | ε = 1/10: K, E | min at ε = 1/2: K, E |
|---|---|---|---|---|
| 2 | 0.027, 0.060 | 0.090, 0.142 | 0.533, 0.374 | −1.28, −4.16 |
| 3 | 0.031, 0.059 | 0.139, 0.164 | 0.482, 0.482 | −2.31, −3.67 |
| 4 | 0.056, 0.088 | 0.181, 0.211 | 0.436, 0.381 | −3.45, −5.47 |
| 5 | 0.060, 0.088 | 0.220, 0.237 | 0.476, 0.466 | −3.22, −5.57 |
| 6 | 0.081, 0.114 | 0.234, 0.244 | 0.434, 0.444 | −4.28, −7.06 |
| 7 | 0.088, 0.115 | 0.241, 0.252 | 0.474, 0.466 | −4.43, −7.20 |
| 8 | 0.093, 0.113 | 0.242, 0.257 | 0.467, 0.458 | −6.32, −6.99 |
| 9 | 0.094, 0.113 | 0.261, 0.256 | 0.455, 0.459 | −5.04, −7.66 |
| 10 | 0.114, 0.132 | 0.274, 0.275 | 0.458, 0.457 | −5.16, −6.95 |
| 11 | 0.114, 0.131 | 0.295, 0.287 | 0.466, 0.466 | −5.72, −6.98 |
| 12 | 0.144, 0.154 | 0.280, 0.288 | 0.451, 0.445 | −6.06, −8.92 |

* **H1 holds:** the inequality fails on a positive fraction of the range at every `n` and `ε`: about 3% to 14% for the
  level's own kernel (`ε = 1`), 9% to 30% at `ε = 1/2`, about half at `ε = 1/10`.
* The failures run to the end of the scanned range in almost every case. The exceptions are the level's own kernel at
  `n = 2, 3, 4`, last negative at `τ = 46.1, 108.9, 308.8`.
* **H2 holds:** the determinant's kernel has the lower minimum in 33 of 33 cases (for instance `−7.10` against `−3.00` at
  `n = 2`, `ε = 1`, both at `τ → 0`). Its whole local factors put every power of a prime in phase; that is a difference of
  far frequencies only (C3), so it changes the pointwise picture and not the form.

## M2′: the step as a form on level-`(n+1)` windows
Least eigenvalues relative to the `L²` Gram matrix, basis sizes 24 and 36:

| n | level `n+1`, all windows | level `n+1`, photon-free | stretched level `n` | step at ε = 1/2 | step at ε = 1/10 | `κ_n` |
|---|---|---|---|---|---|---|
| 2 | 9.7·10⁻⁸, 8.1·10⁻⁸ | 1.40·10⁻³, 1.22·10⁻³ | 1.58·10⁻³, 1.49·10⁻³ | −0.3646, −0.3651 | −0.796, −0.798 | 1.9·10⁻⁶, 1.6·10⁻⁶ |
| 3 | 1.3·10⁻¹², 1.3·10⁻¹² | 2.2·10⁻⁷, 1.8·10⁻⁷ | 9.7·10⁻⁸, 8.1·10⁻⁸ | −0.6626, −0.6632 | −1.242, −1.253 | below 10⁻⁹ |
| 4 | −6·10⁻¹⁸, 1·10⁻¹⁶ | 5.8·10⁻¹², 5.7·10⁻¹² | 1.3·10⁻¹², 1.3·10⁻¹² | −0.8308, −0.8312 | −1.629, −1.633 | below 10⁻⁹ |

* **H3′ holds:** at `ε = 1/2` the step form has a negative direction at `n = 2, 3` (and 4), the same to three digits at both
  sizes (and at sizes up to 96 after the run: `−0.3658`, `−0.6644`). A negative value on an explicit window is a failure of
  the step for that `ε` whatever far frequencies are added (duality), and it does not depend on the basis having converged.
* **`κ_n`:** the step can hold only with `1 − ε ≤ κ_n`. At `n = 2`, `κ ≈ 2·10⁻⁶` (`1.3·10⁻⁶` at size 96); at `n = 3, 4` it is
  below the resolution. So the stretched level below can enter the step with a weight of about a millionth at most: the
  step is, to that accuracy, the statement of the level itself.
* Why: the level-`(n+1)` form has a window with value near `10⁻⁷‖g‖²` (level 3), `10⁻¹²` (level 4), below `10⁻¹⁵` (level 5),
  and on that window the stretched lower form is of order `0.1‖g‖²`. The ratio is `κ`.
* A by-product, not registered: the full form's least eigenvalue (all windows) is far below the photon-free one at the same
  level: `8·10⁻⁸` against `1.2·10⁻³` at level 3, `1.3·10⁻¹²` against `1.8·10⁻⁷` at level 4. Double precision does not resolve
  level 5 (`±10⁻¹⁶`).

## What the run says and does not say
* The sealed step `fullLevel_succ_of_domination` cannot carry an induction over the levels: with any useful weight on the
  level below it is false as a form, already from level 2 to level 3 where both levels are theorems.
* It does not say the levels fail. The level's own form is nonnegative at every size tested (level 3 sealed; levels 4 and 5
  positive to the resolution).
* Nothing here is a statement about RH; the basis values are upper bounds on least eigenvalues, the negative ones included.

## After the run
`sd_posthoc.py`: the convergence table of C7 and the step eigenvalues at sizes up to 96 (`posthoc.json`). The Gram matrix's
condition number grows from `10⁵` to `2·10⁷` over those sizes.
