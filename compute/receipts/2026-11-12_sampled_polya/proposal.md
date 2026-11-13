# sampled_polya — proposal (registered 2026-11-12, before any computation)

Item 4 of `dag/plans/2026-11-10_wire_routes.md`: "the sampled-Pólya-kernel test for the Lee–Yang route (roots of
`Σ_k Φ(σ(k − N/2)) z^k` on the circle, then the inverse fit)". The route's open input (that plan, row "Lee–Yang / Ruelle"; and
`intake/raw/plans_2026-11-01/ruelle/CONNECTIONS.md` §(b)) is `XiIsLeeYangLimit`: `Ξ` a locally uniform limit of centred ferromagnetic
partition functions; the sealed door used here is `RH.ConnectRuelle.rh_of_leeYang_ising_diagonal` (ferromagnets `J ≥ 0` on `n` sites,
`β > 0`, scales `σ`, constants `c ≠ 0`, `c · e^{−iσnt/2} · Z_J(e^{iσt}) → Ξ(t)` locally uniformly; its Vitali form
`rh_of_leeYang_ising_diagonal_vitali` splits the convergence into `hbd` and `hseg`, `intake/raw/plans_2026-11-11/vitali_leeyang/`).
The tied-scale run (`compute/receipts/2026-11-10_leeyang_tied_scale/`) built the polynomials from the zeros; this run builds them
from Pólya's kernel, without the zeros. It proves nothing.

## Objects (fixed before the run)
* `Φ(u) = Σ_{n ≥ 1} (2π² n⁴ e^{9u/2} − 3π n² e^{5u/2}) e^{−π n² e^{2u}}`: the repository's `RH.Thesis.Polya.Phi`
  (`Definitions/Def_RH_Thesis_Polya.lean`), even, positive, with `∫_ℝ Φ(u) cos(zu) du = ½ Ξ(z)` (sealed `RH.Hardy.PhiHat_eq_xiLine`,
  `z = 2πξ`; `Ξ(z) = ξ(½ + iz)`). Computed by the series for `u ≥ 0` (terms while `π n² e^{2u} ≤ dps · log 10 + 50`) and `Φ(−u) = Φ(u)`.
* The sampled kernel: `N` even, `σ > 0`, the window `L = σN/2`, samples `u_k = σ(k − N/2)`, `k = 0 … N`, and
  `Q_{N,σ}(z) = Σ_{k=0}^{N} Φ(u_k) z^k` (palindromic, positive coefficients). Its centred normalised approximant
  `W_{N,σ}(t) = e^{−iσNt/2} Q_{N,σ}(e^{iσt}) / Q_{N,σ}(1) = T(σt)/T(0)`, `T(θ) = Σ_k Φ(u_k) cos((k − N/2) θ)`; as `σ → 0` at fixed `L`,
  `σ T(σt) → ∫_{−L}^{L} Φ(u) cos(tu) du` (the hard-truncated transform `½ Ξ_L(t)`), and `Ξ_L → Ξ` as `L → ∞`. It is the door's
  approximant with `c = 1/Z_J(1)` whenever `Q_{N,σ}/Q_{N,σ}(0)` is a ferromagnet's `Z_J`.
* Grid: `L ∈ {0.25, 0.5, 0.75, 1.0, 1.25, 1.5, 1.75, 2.0}` × `N ∈ {4, 6, 8, 10, 12, 14, 16, 24, 32, 48, 64, 96, 128, 192, 256}`
  (120 polynomials), `σ = 2L/N`.
* **On the circle.** `Q` has all `N` roots on `|z| = 1` exactly when `T` has `N/2` zeros in `(0, π)` (`T(θ) = R(cos θ)`, `R` of degree
  `N/2`), i.e. when `W` has only real zeros. Measured: the sign changes of `T` on `(0, π)` at `40N` equally spaced points (mpmath,
  `dps = 120`); `n_c` = twice that count, the roots found on the circle. On circle: `n_c = N`. For `N ≤ 64` also every root by
  `mpmath.polyroots` (`dps = 150`), classified on the circle if `| log|z| | < 10⁻³⁰`; off: the others, reported with `log|z|` and
  angle. For `N > 64`, off the circle: `n_c < N` with the same count at `160N` points.
* **The inverse fit** (as `leeyang_tied_scale`, its proposal df10a293): for every on-circle `Q` with `N ≤ 14`: `a_k = Φ(u_k)/Φ(u_0)`
  (`a_0 = 1`; `β = 1` without loss, since `β` scales `J`); necessary conditions `a_k > 0`, `a_k ≤ C(N, k)`; `J` symmetric, zero
  diagonal, `J_ij ≥ 0`; minimise `Σ_{k=1}^{N−1} (log a_k(J) − log a_k)²` by scipy `least_squares` (`trf`, bounds `[0, ∞)`,
  `xtol = ftol = gtol = 10⁻¹⁵`, `max_nfev = 20000`, the exact Jacobian `∂ a_k/∂J_ij = −2 Σ_{|S| = k, S separates i, j} e^{−2 cut(S)}`),
  12 starts `J ~ U[0, 1]`, numpy `default_rng(20261112 + 1000 · round(100 L) + N)`; all `2^N` subsets. Solved: `r = max_k |log a_k(J)
  − log a_k| ≤ 10⁻⁸`; failed: no start with `r ≤ 10⁻⁴`. Reported: `r`, `J_min > 0`, `#{J = 0}`, `J_max`, the realised root angles
  against `Q`'s.
* Approach to `Ξ`: `E(N, σ) = max |W − Ξ/Ξ(0)| / max |Ξ/Ξ(0)|` on `t = ρ e^{iφ}`, `ρ ∈ {0, 0.5, …, 10}`, `φ = 2πk/24` (the tied-scale grid;
  `Ξ` by mpmath, `dps = 30`). Zeros: for on-circle `Q`, the approximant's zeros `t_j = θ_j/σ` against `γ_1 … γ_5`, the error
  `max_{j ≤ 5, γ_j < π/σ} min_i |t_i − γ_j|`.

## Disclosure (searched: `git grep` for Pólya / Phi / sampled / Lee–Yang in `LIVE_PROOF.md`, `compute/`, `intake/raw/`, `dag/`)
Seen before: `leeyang_tied_scale` (2026-11-10; products of `z² − 2 cos(σγ_j) z + 1` from the zeros at tied scales are exact
ferromagnets for `M ≤ 6`, `N ≤ 12`, the smallest coupling falling to 10⁻¹⁴; `E` 0.725 … 0.502 for `M = 1 … 6`; stopped at `M = 7`);
the thesis's `intake/raw/thesis_rh/sage/325_truncated_transform_strip.sage` and its output `_out/325_truncated_transform_strip.jsonl`
(2026-09-11): the continuous hard truncation `Ξ_L(z) = 2∫_0^L Φ cos(zu) du`, the `σ → 0` limit of this family at window `L`, has only
real zeros in the box `[0.5, 60] × [−4, 4]` at `L = 0.3, 0.5, 1.8, 2.5, 3.2` and one non-real pair there at `L = 0.8, 1.0, 1.3`; the
thesis's `286_inverse_leeyang_zeta_zeros.sage` (inverse Lee–Yang from the zeros, `n ≤ 7`) and `284`, `283` (Brandt-built ferromagnets).
Nothing has computed the sampled kernel as coefficients, its roots, or an inverse fit of it.
Expected before the run (reasoning, not data): if all roots are on the circle then `a_k ≤ C(N, k)` (each factor `z² − 2 cos θ z + 1` is
dominated coefficientwise by `(1 + z)²`). At the edge, `a_1/a_0 = Φ(L − σ)/Φ(L) ≈ e^{2πσ e^{2L}}` must be at most `N`, so a window `L`
needs about `N log N ≥ 4π L e^{2L}`: `N ≳ 90` at `L = 1.5`, `≳ 150` at 1.75, `≳ 250` at 2.0, and `L ≲ 0.7` at `N = 14`. So the inverse
fit (feasible to `N = 14`) is expected only at small windows, where `W` is far from `Ξ`.

## HYPOTHESIS
* **HR** (Lee–Yang past the edge): at `L = 1.5` and `L = 1.75`, `Q_{N,σ}` has all its roots on the unit circle at `N = 192` and at
  `N = 256`.
* **HF** (the inverse fit): at least three on-circle `Q` with `N ≤ 14` exist in the grid, and every one of them is solved.

## WHAT WOULD REFUTE IT
* **RR**: at `L = 1.5` or `L = 1.75`, `Q_{N,σ}` is off the circle (by the definition above) at `N = 192` or at `N = 256`. (A negative
  about this family at these windows and sizes, not about `XiIsLeeYangLimit`.)
* **RF**: some on-circle `Q` with `N ≤ 14` fails (no start reaches `r ≤ 10⁻⁴`).

## Verdict rule (two parts; any failed control makes both inconclusive)
* Part R: positive if HR; negative if RR; inconclusive otherwise.
* Part F: positive if HF; negative if RF; inconclusive otherwise.
* Reported with no verdict: the map of `n_c/N` over the whole grid; the off-circle roots (`N ≤ 64`); the necessary conditions at every
  grid point; `E`; the zero errors; `L = 2.0`.

## Controls
* C1: `Φ(u)` by the series at `u` and at `−u` (terms while `π n² e^{2u} ≤ dps · log 10 + 50`, `dps = 60`) agree to relative `10⁻⁴⁰` at
  `u ∈ {0.1, 0.3, 0.6, 1.0}`.
* C2: the normalisation against `Ξ`: `2σ T(σt)` at `L = 3`, `σ = 0.01` equals `Ξ(t)` at `t = 0, 5, 20` to relative `10⁻²⁰` and is below
  `10⁻²⁰ |Ξ(0)|` at `t = γ_1`.
* C3: for `N ≤ 64`, the root count on the circle by sign changes equals the count by `polyroots` at every grid point.
* C4: for `N > 64`, the sign-change count at `40N` points equals the count at `160N` points at every grid point.
* C5: the solver control of `leeyang_tied_scale` (a random ferromagnet on 10 sites, seed 7, its own coefficients as the target) reaches
  `r ≤ 10⁻⁸`; the exact Jacobian agrees with central finite differences (step `10⁻⁶`) to relative `10⁻⁵` at that ferromagnet.

## NODES
`RH_ConnectRuelle_rh_of_leeYang_ising_diagonal`, `RH_ConnectRuelle_rh_of_xiIsLeeYangLimit` (context only; no statement edited);
context `RH.Thesis.Polya.Phi`, `RH.Hardy.PhiHat_eq_xiLine`, intake `RH.VitaliLeeYang.rh_of_leeYang_ising_diagonal_vitali`.
