# THERMAL: "thermo is always positive" against the chessboard's Schwarz inequality

Tom, 2026-11-20/21, after being told that a chessboard estimate needs a Schwarz inequality (reflection positivity)
across a wall and that on our side that is Weil positivity itself: **"thermo is always positive"**. The idea taken
here: the thermal (archimedean) side of the Weil form is positive at every level and should give the positive
reference form and the Schwarz inequality, with the primes as what is measured against it.

Files of this pass (all in `intake/raw/plans_2026-11-20/chessboard_rungs/`): `ThermalChessboard.lean` (Lean),
`build_thermal.sh` (compiles it with `lake env lean`; output `ThermalChessboard.out`), `scratch/thermal_kernels.py`
(+ `.out`, section A), `scratch/thermal_split.py` (+ `thermal_split_J48.out`, `thermal_split_J64.out`, section B),
`scratch/thermal_carry.py` (+ `.out`, section D). All numbers are quick tests (scratch), as measured; none is a receipt.

## 0. What was searched, and what the record already has

Searched: `dag/graph.jsonl` for `AttackThermal.*`, `Thermo47.*`, `RH.Counting.*`, `Levy*`, `Throat*`; the sealed
statements `Theorems/Thm_RH_Counting_A_thermal_*`, `…_throat_eq_thermal`, `…_throat_is_thermal`,
`Thm_RH_Counting_B_weilForm_thermal`, `Thm_RH_Thesis_Throat_*`, `Thm_RH_Thesis_LevyEnergy_*`,
`Thm_RH_BerryKeating_Plancherel_throat_spectral`; `compute/INDEX.md` for thermal / archimedean / Lévy / Gram /
generalised eigenvalue / reflection positivity. Found and used:

* `RH.Thesis.LevyEnergy.arch_eq_levy` (sealed): the archimedean term is `k(0)‖g‖² + levyEnergy g`, `k(0) = ψ(¼) − log π`
  `= −5.37218`; `arch_ge_k0`: `levyEnergy ≥ 0`. **This is the precise form of "thermo is always positive" in the record**:
  the thermal part is a positive Lévy (jump) energy plus a *negative* constant times the square norm.
* `RH.Thesis.LevyEnergy.weilForm_eq_ground_state` (sealed): `W_x(g) = 2M₀² + E(g) + C_x(g) + (k(0) − 2S_x)‖g‖²`, with
  `E = levyEnergy ≥ 0`, `C_x = combEnergy x ≥ 0` (`combEnergy_nonneg`, Vendor/Nov02/LevyEnergy.lean: each prime enters as
  a positive jump `2Λ(n)n^{-½}(‖g‖² − A_g(log n))`), `S_x = Σ_{n≤x} Λ(n)n^{-½}`. So both the thermal side and the primes
  are positive forms; what is negative is the mass `(2S_x − k(0))‖g‖² = (2S_x + 5.372)‖g‖²`.
* `RH.Thesis.Throat.throat_posDef`, `throatN_posDef` (sealed): `sech^{n/2}` is a positive-definite translation kernel;
  `RH.BerryKeating.Plancherel.throat_spectral` (sealed): `1/√cosh x = (1/π)∫ ‖𝓜ξ(½+it)‖² cos(xt) dt`.
* `RH.Counting.B.weilForm_thermal` (sealed): on pole-free windows `W_x = floorTerm − flipTerm`, `floorTerm = (2/π)∫ĝ²θ'`.
  Since `θ' = k/2`, `floorTerm(g) = (1/π)∫ĝ²k` is the archimedean term itself (called `T` below).
* Receipts: `2026-11-16_golden_low_levels` (the lowest value `μ(x)` of `T` on even pole-free windows, 2 ≤ x < 4,
  first negative at x = 3.30: the receipt's table and the numbers of B below agree to 7 digits);
  `2026-11-01_widen_budget` (λ_min of the photon-free Weil form at integer levels 2…40, the budget of one widening
  step; NEG); `2026-10-30_cand_sos` (is `W_x` a nonnegative combination of PSD atoms: pole square, Lévy atoms, prime
  atoms, translates; NEG); `2026-10-26_kappa_resonance` (generalised eigenvalues of `arch − comb` along L; NEG);
  `2026-11-12_odd_prime_two_cert` (the prime 2 keeps the odd sector positive at 11/5 where the archimedean part alone
  is negative; positive); `2026-11-17_golden_ladder`.
* Not read: `Thermo47.*` beyond its names (they are E8/cuboctahedron/Chebyshev combinatorics, none states a positivity of
  a form on windows); `AttackThermal.*` beyond the statement names (digamma splittings of `archKernel`; `archKernel_lt_cont`
  is an upper bound, not a positivity); `KerrMechanism`, `HawkingPage` (not opened); `BoundGivesHeat`, `HeatRamanujan`
  (theorem list and module header only: Ramanujan bounds at one prime and the heat of a pair; no positivity of a thermal
  form, no Schwarz inequality across a wall); ym_gap was not reopened for this pass beyond what `NOTES.md` of this folder
  records (`ChessThermal.thermalPart_sq_le`, `CubeA1gBraid.tickA` were not read line by line).

## A. Which thermal objects are positive, and in which sense

`K_h(u) = thermal h u = (cosh u)^{-2h}`; `k(τ) = Re ψ(¼ + iτ/2) − log π = 2θ'(τ)`; numbers from `scratch/thermal_kernels.out`
(200 random configurations of 2 to 12 points per row) and `scratch/thermal_split_J64.out`.

| object | sense | status |
|---|---|---|
| `thermal h u`, pointwise | `> 0`, even, `= 1` at 0 | proved, sealed (`thermal_pos`, `thermal_even`, `thermal_zero`) |
| `thermal h u ≤ 1` (h ≥ 0) | pointwise bound | proved here (`thermal_le_one`) |
| `K(u − v) = sech(u−v)^{2h}` | positive-definite translation kernel; spectral density `∫ sech^{2h}(u) cos(ωu) du = 2^{2h−1}|Γ(h+iω/2)|²/Γ(2h) > 0` | proved, sealed, for `h = n/4` (`throat_posDef`, `throatN_posDef`); the density at `h = ¼` is the throat `|Γ(¼+iω/2)|²` (`throat_spectral`, `throat_eq_thermal`); measured here for h = ¼, ½, 1: smallest Gram eigenvalue ≥ 8·10⁻¹⁴ (round-off), density formula to 5·10⁻¹³ |
| `K(u + v)` on `u, v > 0` (Osterwalder–Schrader reflection across the wall `u = 0`) | **fails** at 2×2 for every `h > 0`: `K(2a)K(2b) − K(a+b)² < 0` for `a ≠ b`, because `sech^{2h}` is strictly log-concave (`cosh(a+b)² < cosh 2a · cosh 2b`) | **false, proved here** (`thermal_hankel_det_neg`, `thermal_not_reflectionPositive`); measured: det = −8.887·10⁻² at (a,b) = (0.1, 1), h = ¼; most negative eigenvalue/largest of random Hankel Grams −0.060 (h = ¼), −0.084 (½), −0.139 (1) |
| archimedean term `T(g) = (1/π)∫ĝ²k` (= `floorTerm`) on windows | `T = k(0)‖g‖² + E(g)`, `E` = Lévy jump energy **≥ 0**, `k(0) = −5.37218` | `E ≥ 0` proved, sealed (`arch_eq_levy`, `arch_ge_k0`); `T` itself is not positive |
| `T` on even pole-free windows of level x | positive definite only for x < 3.30 | measured (B): smallest eigenvalue +0.08250 at x = 3, −0.05091 at 3.5, −1.3171 at 48; negative directions: 1 (3.5 ≤ x ≤ 8), 2 (12–24), 3 (48). False above 3.30 (as in `2026-11-16_golden_low_levels`) |
| `θ'(τ) = k(τ)/2`, the τ-density of `T` | negative for `0 ≤ τ < τ₀ = 6.28983598884` (the minimum of θ), `k(0) = −5.37218`, `k(1) = −2.025`, `k(10) = +0.464` | measured; so `T` is not a positive form in the τ variable |
| prime jump energy `C_x(g) = Σ_{n≤x} 2Λ(n)n^{-½}(‖g‖² − A_g(log n))` | `≥ 0` | proved (`combEnergy_nonneg`, `sq_sub_autocorr_nonneg` sealed) |
| `Q_x = 2M₀² + E + C_x` (ground-state reference) | positive semidefinite at every level | proved (sum of the above); `W_x = Q_x − (2S_x − k(0))‖g‖²` sealed (`weilForm_eq_ground_state`) |

So: "thermo is always positive" is true for the **modulus** side (`thermal`, the throat `|Γ(¼+iτ/2)|²`, the
translation kernel `K(u−v)`) and for the **Lévy energy** `E` (and, the same way, the primes' jump energy `C_x`). It is
false for the **phase** side that actually sits in `weilForm` (`θ' < 0` below τ₀ = 6.2898, `T` indefinite from x = 3.30),
and false for the **reflected** kernel `K(u+v)`, which is the one a chessboard's Schwarz inequality across a wall needs.

## B. The split thermal minus primes, measured

`W_x = T − P_x` on pole-free windows (`weilForm_thermal`), `T = floorTerm`, `P_x = flipTerm = 2Σ_{n<x}Λ(n)n^{-½}A_g(log n)`.
Basis: the record's even Legendre basis on `[−½log x, ½log x]` (`J` = 64 functions, 63 after the pole constraint),
matrices from `compute/sage/breathing_ladder/breathing_ladder.py::level_real` unchanged, cache `.lake/breathing/cache64.json`
(the one `2026-11-16_golden_low_levels` used), mpmath dps 110, 400 Gauss nodes; control run J = 48, dps 60, 300 nodes.
All eigenvalues are relative to `‖g‖²` (the G-orthonormal coordinates of the pole-free subspace). Script
`scratch/thermal_split.py`; output `scratch/thermal_split_J64.out` (and `_J48.out`), 18 s wall.

* `λ_min(T)`: the thermal (archimedean) form alone. `E = T − k(0)` the Lévy energy. `Q = W + (2S_x − k(0)) = E + C_x`.
* Weil positivity on this space is `λ_min(W) ≥ 0`, equivalently `r_Q := (2S_x − k(0))/λ_min(Q) ≤ 1` (the mass against the
  positive reference `Q`), equivalently `λ_max(P − k(0) against E) ≤ 1` (primes plus the mass `|k(0)|` against the Lévy
  energy; it agrees with `r_Q` to the printed digits). The ratio asked for, `λ_max(P against T)`, is defined only while
  `T` is positive definite, i.e. at x = 3 only among the tested levels.

| x | primes < x | λ_min(T) | #neg(T) | λ_min(E) | λ_min(W) J=64 | λ_min(W) J=48 | 2S_x − k(0) | λ_min(Q) | 1 − r_Q | λ_max(P against T) |
|---|---|---|---|---|---|---|---|---|---|---|
| 3 | 2 | +0.082504 | 0 | 5.4547 | 9.453e-04 | 9.456e-04 | 6.3524 | 6.3534 | 1.49e-04 | 0.993684 |
| 3.5 | 2,3 | −0.050910 | 1 | 5.3213 | 1.185e-05 | 1.187e-05 | 7.6210 | 7.6210 | 1.56e-06 | undefined (T indefinite) |
| 4 | 2,3 | −0.154332 | 1 | 5.2179 | 9.870e-08 | 9.908e-08 | 7.6210 | 7.6210 | 1.30e-08 | undefined |
| 5 | 2,3,4 | −0.307884 | 1 | 5.0643 | 3.143e-12 | 3.174e-12 | 8.3142 | 8.3142 | 3.78e-13 | undefined |
| 6 | 2–5 | −0.419480 | 1 | 4.9527 | 8.214e-17 | 8.299e-17 | 9.7537 | 9.7537 | 8.42e-18 | undefined |
| 8 | 2–7 | −0.576775 | 1 | 4.7954 | 1.407e-26 | 1.516e-26 | 11.2247 | 11.2247 | 1.25e-27 | undefined |
| 12 | 2–11 | −0.770801 | 2 | 4.6014 | ≤ 4.065e-45 | 8.589e-39 | 13.8932 | 13.8932 | ≤ 2.9e-46 | undefined |
| 16 | 2–13 | −0.895027 | 2 | 4.4772 | ≤ 1.203e-53 | 5.179e-46 | 15.3160 | 15.3160 | ≤ 7.9e-55 | undefined |
| 24 | 2–23 | −1.057772 | 2 | 4.3144 | ≤ 4.459e-64 | 8.798e-54 | 19.6954 | 19.6954 | ≤ 2.3e-65 | undefined |
| 48 | 2–47 | −1.317113 | 3 | 4.0551 | ≤ 2.282e-79 | (−3.4e-60: below dps 60) | 28.1088 | 28.1088 | ≤ 8.1e-81 | undefined |

Readings, as measured:

1. **The thermal form `T` is not positive definite above x ≈ 3.30** (first negative level 3.30 in
   `2026-11-16_golden_low_levels`; the values at 3, 3.5, 4 agree with that receipt to 6 digits: 0.0825036, −0.0509099,
   −0.154332). Its negative directions grow with the level (1, 2, 3 at 3.5, 12, 48), roughly the even pole-free modes
   whose frequency is below τ₀ = 6.29, where θ' < 0. The Lévy part `E` stays positive (λ_min 5.45 → 4.06, slowly
   decreasing) and the mass `2S_x − k(0)` grows (6.35 → 28.1). So the positive thermal object is `E`, and against it the
   measured quantity is not "the primes" but "the primes plus the constant 5.372".
2. **Weil positivity holds on every tested space, with a margin that collapses** along the doubling: `1 − r_Q`
   = 1.5·10⁻⁴ (3), 8.4·10⁻¹⁸ (6), ≤ 2.9·10⁻⁴⁶ (12), ≤ 2.3·10⁻⁶⁵ (24), ≤ 8.1·10⁻⁸¹ (48); `log₁₀ λ_min(W)` = −3.0, −16.1,
   ≤ −44.4, ≤ −63.4, ≤ −78.6 on the rungs 3, 6, 12, 24, 48. The J = 48 and J = 64 values agree to 1% up to x = 8; above, the
   J = 64 value is an upper bound that is still falling with J (the true infimum is smaller). The ground state is the
   near-null direction of the Weil form (the record's photon-free ground state, `2026-11-01_widen_budget`), not a
   numerical artefact of this script: the second eigenvalue is 6.6·10⁻¹ (3), 1.8·10⁻¹¹ (6), 1.3·10⁻³⁸ (12), 4.0·10⁻⁷³ (48).
3. Along `x → 2x`, the ratio "mass / Lévy-plus-primes" goes to 1 to within 10⁻¹⁸ already at 6: no inequality of the form
   "primes ≤ (1 − δ) · thermal" with a fixed δ > 0 holds on these spaces at any rung from 6 on.

## C. The chessboard with the thermal form as the positive reference

**Candidates tested.**

1. *Reflection across a wall with the thermal kernel* (`z(B) = |⟨θF_B, F_B⟩_K|`, `θ` the reflection `u ↦ −u` of the
   log variable, `K = thermal h`): the Schwarz inequality across the wall needs `Σ cᵢcⱼ K(uᵢ + uⱼ) ≥ 0` on `u > 0`.
   **False** for every `h > 0`, at 2 × 2 (A; Lean `thermal_hankel_det_neg`, `thermal_not_reflectionPositive`).
   The reason is structural: `sech^{2h}` is log-concave, while a reflection-positive kernel on a half line is a Laplace
   transform of a positive measure (log-convex). Expanding `sech^{2h}(u) = 2^{2h} Σ_k binom(−2h, k) e^{−(2h+2k)u}`, the
   coefficients alternate in sign.
2. *The same with the Weil form's own thermal part `T`*: `T` is indefinite from x = 3.30 (B), so it is not a reference.
3. *A Gram representation across each wall* (`z(B) = |⟪u_B, v_B⟫|`, the folds giving `‖u_B‖²`, `‖v_B‖²`): the Schwarz
   inequality then holds (Lean `schwarz_of_gram`) and the chessboard applies (`chessboard_of_gram`). With the thermal Gram
   form `tpair x a b = Σᵢⱼ aᵢbⱼ/√cosh(xᵢ − xⱼ)` (positive by the sealed `throat_posDef`) Cauchy–Schwarz holds at every
   configuration and level (`tpair_schwarz`), so this is the candidate that **holds unconditionally**. The marking on one
   coin, `z(B) = |tpair(v(B heads), v(B tails))|`, satisfies the Schwarz inequality across the coin's wall
   (`schwarz_of_tpair`), and `chessboard_coins_one` gives (`oneCoin_thermal_chessboard`)
   `|tpair(v true, v false)|² ≤ tpair(v true, v true)` when `tpair(v false, v false) ≤ 1`: **Cauchy–Schwarz again**.
   On `k` coins with a product of such pairings over the edges of the cube the Schwarz inequality also holds, and the
   chessboard returns, again, the product of the edge Cauchy–Schwarz inequalities (checked on paper, not in Lean).
4. *The ground-state reference `Q_x = 2M₀² + E + C_x`* (PSD at every level, sealed pieces): the same as 3 with `Q_x` in
   place of `tpair`; not written in Lean because the record has `levyEnergy` only as a quadratic form (a `tsum` of
   squares), not as a bilinear pairing.

**What comes out, and why it says nothing about `weilForm` above 7/2 or about `Gz`.** A chessboard estimate turns a
bound on the full marking into an *upper* bound on one copy: `z(one)^N ≤ c`. Weil positivity is a *lower* bound,
`Q_x(g) ≥ (2S_x − k(0))‖g‖²` (`weilForm_eq_ground_state`): the positive form must beat a mass. An upper bound on a pairing
`|Q(a, b)|` (all that a Schwarz inequality from a positive form can give) never bounds `Q(g)` from below. The chessboard
whose Schwarz inequality *would* carry the lower bound is the one whose cross-wall pairing is the Weil form itself — the
reflected form — and that is Weil positivity (as said to Tom), not supplied by the thermal side. The same for `Gz`: its
open bound is one-sided from above on a count against a main term, and no Cauchy–Schwarz of the thermal form enters it.

## D. The doubling carry

**Proved in Lean** (`ThermalChessboard.lean` §3; all on `propext, Classical.choice, Quot.sound`):

* `stability_of_rungs`, `riemannHypothesis_of_rungs`: **Weil positivity on Tom's rungs `3·2^(k+1)` (6, 12, 24, 48, …)
  alone gives `RiemannHypothesis`** — a window of level x is a window of every higher level and sees no prime above x
  (sealed `isWindow_mono`, `weilForm_eq_of_le`), then the sealed `stability_iff_rh` and `riemann_hypothesis_of_zeta_ne_zero`.
  The rung 3 and all levels ≤ 7/2 are the sealed base (`rung_three`), not needed by the door.
* `weilForm_double`: `W_{2x}(g) = W_x(g) − 2(primeComb(2x) g − primeComb x g)`.
* `carry_split`, `SplitCarryAt`, `riemannHypothesis_of_splitCarry`: if on every window of level `2x` the form at `x`
  (thermal part, pole, old primes) is `≥ α‖g‖²` and the new primes in `(x, 2x]` cost `≤ β‖g‖²` with `β ≤ α`, positivity
  holds at `2x`; at every rung `3·2^k` this gives `RiemannHypothesis`. Its hypothesis is two eigenvalues per rung.

**Measured** (`scratch/thermal_carry.py`, `scratch/thermal_carry.out`; even pole-free windows of level 2x, J = 64,
dps 110): `α = λ_min(W_x on level-2x windows)`, `β = λ_max(new primes)`, and the same relative to the Lévy energy,
`θ = λ_min(W_x against E)`, `θ' = λ_max(new primes against E)`.

| x → 2x | new primes | α | β | θ | θ' | λ_min(W_{2x}) |
|---|---|---|---|---|---|---|
| 1.75 → 3.5 | 2, 3 | −0.0509 | 0.9009 | −0.0096 | 0.1230 | 1.19e-05 |
| 3 → 6 | 4, 5 | −0.0890 | 0.8595 | −0.0154 | 0.1195 | 8.21e-17 |
| 3.5 → 7 | 4, 5 | −0.3034 | 0.9638 | −0.0522 | 0.1340 | 1.06e-21 |
| 4 → 8 | 5, 7 | −0.3464 | 1.1760 | −0.0575 | 0.1607 | 1.41e-26 |
| 6 → 12 | 7, 8, 9, 11 | −0.4838 | 1.3499 | −0.0849 | 0.1693 | 4.07e-45 |
| 8 → 16 | 9, 11, 13 | −0.4679 | 1.3606 | −0.0724 | 0.1900 | 1.20e-53 |
| 12 → 24 | 13, 16, 17, 19, 23 | −0.6352 | 1.5728 | −0.1016 | 0.2279 | 4.46e-64 |
| 24 → 48 | 25 … 47 (9 prime powers) | −0.7335 | 1.7439 | −0.1317 | 0.3376 | 2.28e-79 |

**The split carry fails at every tested rung, and with the wrong sign, not by a small amount**: `α < 0` (the form at x
on the wider windows of level 2x is already negative — without the new primes the wider windows are not positive), while
`W_{2x} ≥ 0`. So on the critical direction the new primes *raise* the form: they are not a cost to be bounded by the
thermal form but the term that restores positivity. Any carry "thermal inequality + bound on the new primes" in this
split is false; `SplitCarryAt` is false at each measured rung (1.75 is not a rung; it is the step into the base).

## E. Answer

**Does "thermo is always positive" supply the chessboard's Schwarz inequality?** No. What is always positive is the
modulus side — `thermal h`, the throat `|Γ(¼ + iτ/2)|²`, the translation kernel `sech^{2h}(u − v)` (sealed
`throat_posDef`) — and the Lévy energy `E` in `W_x = 2M₀² + E + C_x − (2S_x − k(0))‖g‖²` (sealed `arch_eq_levy`,
`weilForm_eq_ground_state`). A positive form gives a Cauchy–Schwarz inequality at every level, and the chessboard runs on
it (`chessboard_of_gram`, `oneCoin_thermal_chessboard`), but what it returns is Cauchy–Schwarz again: an upper bound on a
pairing. The chessboard's Schwarz inequality across a wall needs the *reflected* kernel `K(u + v)` to be positive, and
for the thermal kernel that fails at 2 × 2 for every `h > 0` (`thermal_not_reflectionPositive`: `sech` is log-concave).
The thermal term that actually sits in `weilForm`, the phase `θ' = k/2`, is negative below τ₀ = 6.2898, and the form `T`
is indefinite from x = 3.30 (one to three negative directions at 3.5 … 48). **The smallest remaining statement after
using it** is the ground-state (Poincaré) bound at the rungs: for `k ≥ 0` and every window `g` of level `x = 3·2^(k+1)`,
`2M₀(g)² + E(g) + C_x(g) ≥ (2S_x + 5.3722)‖g‖²` — the mass against the positive thermal-plus-prime jump energy — which by
`riemannHypothesis_of_rungs` gives `RiemannHypothesis` and is equivalent to it (`stability_iff_rh`). Measured on the
record's basis it holds with relative room 1.5·10⁻⁴ at 3, 8.4·10⁻¹⁸ at 6 and ≤ 10⁻⁴⁵ from 12 on; and it cannot be split
into "thermal + old primes ≥ α" and "new primes ≤ β ≤ α" along the doubling (`α < 0` at every rung, D).

## Not done / not checked

* The thermal Gram Schwarz is proved on finite configurations (`tpair`), not as an integral form on windows; `Q_x` as a
  bilinear form is not in Lean.
* The k-coin edge-product chessboard is checked on paper only.
* All eigenvalues are minima over a finite Legendre basis (upper bounds for infima); above x = 8 the smallest eigenvalue
  of `W` is not converged in J (J = 48 and 64 differ by orders of magnitude; both are positive). No receipt: these are
  quick tests and would have to be repeated as an experiment before being cited.
