# flip_temperature — notes (2026-11-08)

Tom: "the flip is temperature", "there is no energy at planck scale extremal blackholes", "posittivty agresing as the compression
vector always + into time", "Yes, in scratch", "49 is in you can move to intake folder".
`FlipTemperature.lean`: 7 theorems, no `sorry`, standard axioms; intake, not built.

* **The repo already has temperature against flips.** Sealed `RH.Counting.B.rh_iff_floor_ge_flips`: RH iff `flipTerm x g ≤ floorTerm g`
  on every pole-free window of every level, with `floorTerm = (2/π)∫ĝ²θ′` (the Riemann–Siegel phase derivative, half the archimedean
  kernel: the "thermal floor") and `flipTerm = (2/π)∫ĝ²P_x`, `P_x(τ) = Σ_{n≤x} Λ(n) n^{−1/2} cos(τ log n)` (the "prime half-flips").
  The temperature reading (`β = 2π`, KMS) is docstrings only in `intake/raw/plans_2026-11-01/counting/Counting.lean`.
* **The flip rate is the temperature.** In complex time the boost is a rotation of period `β = 2π/κ`; a half-weight phase is `(−1)ⁿ`
  after `n` periods (`flip_pow`), so flips per unit time `1/β = κ/(2π)` (`flipRate_eq_temp`). The Counting flip `cosh(z + iπ) = −cosh z`
  is one period: `x = πt/β` turns `t ↦ t + iβ` into `x ↦ x + iπ` (`counting_flip_period`, from the sealed `two_half_flips`).
* **Rung temperatures and the extremal limit.** With `κ₋ = (D − 2)/D`, `κ₊ = (D − 2)/(D(D − 1))` (`KerrComplexTime.foldKerr_kappa`):
  `T₋ = (D − 2)/(2πD) = (D − 1) T₊` (`rung_temps`), and `T₋ → 0` as `D → 2⁺` (`rung_temp_tendsto_extremal`): extremal, no flips.
* **No flips at the bedrock.** At `1 < x ≤ 2` with zero pole moment, `flipTerm x g = 0` and `weilForm x g = floorTerm g`
  (`flipTerm_eq_zero_base`, from `weilForm_floor_sub_flips`, `archKernel_eq_two_thetaDeriv`, `primeComb_eq_zero_of_le_two`).
* **The Lax–Phillips door, read** (`RH.Paths.Scattering.LaxPhillips`, sealed statements). `Z(t) = P_K U(t)` is the compression of the
  wave group to `K`: a semigroup for `s, t ≥ 0` only (`Z_add`), a contraction (`norm_Z_le`), so every eigenvalue has `Re μ ≤ 0`
  (`eigen_re_nonpos`): forward time gives no growth. Under `L.ModularSpectrum` (eigenvalues exactly `s − ½` for the poles `s` of `φ` in
  `0 < Re s < ½`), RH iff every eigenmode decays at least like `e^{−t/4}` (`rh_iff_LP_decay`), iff `Re μ = −¼` (`rh_iff_LP_vertical`).
  Contraction alone gives only `Re s ≤ ½`, already true in the strip; the content is the rate `¼`.
* **`ModularSpectrum` status.** The definition is sealed (`Definitions/Def_RH_Triangle_Scattering.lean`); the existence of a system with
  it, `laxPhillips_modular_exists`, is an open `sorry` in `intake/raw/plans_2026-11-01/scattering/Scattering.lean`, cut from the DAG
  ("not faithfully statable in Mathlib", `dag/triage/B6_triangle_horn.md`); no sealed node proves or uses it beyond the hypothesis.
* **The throat has the RH rate.** The sealed throat `thermal (1/4) x = (cosh x)^(−1/2)` (`h = ¼`) at `x = t/2` (`β = 2π`) lies between
  `e^{−t/4}` and `√2 e^{−t/4}` (`throat_rate`). Read: RH in Lax–Phillips form asks every eigenmode to decay at least as fast as the
  thermal throat. Whether this is more than the number `¼` appearing twice is not tested.
