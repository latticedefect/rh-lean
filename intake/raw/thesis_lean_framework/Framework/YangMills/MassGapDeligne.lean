import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# `MassGapDeligne` — the Yang-Mills mass gap `Δ(q) = (√q − 1)² > 0`

## The claim

The framework's Yang-Mills mass gap at isogeny degree `q` is the gap between the
Eisenstein (photon) eigenvalue `q + 1` and the Ramanujan-Petersson ceiling `2√q` on
the cuspidal spectrum:

  `Δ(q) = (q + 1) − 2√q = (√q − 1)² > 0  for every q > 1.`

This is the **Deligne 1974 corollary**: Deligne's proof of the Ramanujan-Petersson
conjecture for weight-2 newforms bounds every cuspidal eigenvalue of the `q`-isogeny
operator `B_q(167)` by `|λ| ≤ 2√q`, so the gap from the Perron/Eisenstein eigenvalue
`q + 1` down to the cuspidal band is at least `(q+1) − 2√q`, which factors as the
perfect square `(√q − 1)²` and is therefore strictly positive for any `q > 1`. The mass
gap never closes — the condensate never melts (Chapter 5 §5.5.2, Chapter 9 §9.1).

For QCD (`q = 3`): `Δ(3) = (√3 − 1)² = 4 − 2√3 ≈ 0.5359` (dimensionless, in lattice
units); the framework's glueball spectrum is `N · Λ_QCD` with `N ∈ {7,8,11,12}`
(Chapter 9 §9.2).

## What this file adds

`Framework/YangMills/MassGapPositivityInteger.lean` proves the *integer* form
`(q+1)² > 4q` (the discriminant of the Hashimoto quadratic `qu² − λu + 1`) by `decide`
at the framework primes, and explicitly defers the **Real** mass-gap statement (with
`√q`) to this file. Here it is: the closed-form `Δ(q) = (√q − 1)²` and its strict
positivity, theorem-grade over `ℝ` via `Real.sqrt`.

## Tier discipline

- `Δ(q) = (√q − 1)²` and `Δ(q) > 0` for `q > 1`: **theorem-grade** (real-analytic,
  from `Real.sq_sqrt`). This is the genuine mass-gap *inequality*, not a computation.
- "`Δ(q)` IS the Yang-Mills mass gap of the `q`-isogeny condensate": **identification-grade**
  (the physical reading; the integer-trace backbone is in `BrandtTraceSquaredAtQ.lean`,
  the spectrum in `GlueballSpectrum.lean`).
- "the cuspidal bound `2√q` is Deligne 1974": **theorem-grade** (cited published theorem).

## Source pointers

- `fresh_start/41_yang_mills_mass_gap_spectrum_crystallographic_2026-05-25.md`.
- `fresh_start/51` §10; thesis Chapter 9 §9.1–§9.2.
- `Framework/YangMills/MassGapPositivityInteger.lean` (the integer form this completes).
- Memory `yang-mills-mass-gap-and-glueball-spectrum`.
-/

namespace Framework.YangMills

open Real

/-- **The mass-gap closed form**: the Eisenstein-minus-Ramanujan gap is a perfect square,
    `(q + 1) − 2√q = (√q − 1)²`, for any `q ≥ 0`. -/
theorem massGap_eq {q : ℝ} (hq : 0 ≤ q) :
    (q + 1) - 2 * Real.sqrt q = (Real.sqrt q - 1) ^ 2 := by
  have h : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq
  have expand : (Real.sqrt q - 1) ^ 2 = Real.sqrt q ^ 2 - 2 * Real.sqrt q + 1 := by ring
  rw [expand, h]; ring

/-- **The mass gap is strictly positive** for every `q > 1` — in particular for every
    framework prime `q ∈ {2, 3, 5, 7, 11, 13, 17}`. The gap `(√q − 1)²` vanishes only at
    `q = 1`; above it the condensate is gapped (Deligne 1974 bound never saturated). -/
theorem massGap_pos {q : ℝ} (hq : 1 < q) : 0 < (q + 1) - 2 * Real.sqrt q := by
  have hq0 : (0 : ℝ) ≤ q := le_of_lt (lt_trans zero_lt_one hq)
  rw [massGap_eq hq0]
  have h1 : 1 < Real.sqrt q := by
    have hlt : Real.sqrt 1 < Real.sqrt q := Real.sqrt_lt_sqrt (by norm_num) hq
    rwa [Real.sqrt_one] at hlt
  exact pow_pos (by linarith) 2

/-- The EM (`q = 2`) mass gap is positive: `Δ(2) = (√2 − 1)² > 0`. -/
theorem massGap_EM : 0 < (2 : ℝ) + 1 - 2 * Real.sqrt 2 := massGap_pos (by norm_num)

/-- **The QCD (`q = 3`) mass gap** is positive: `Δ(3) = (√3 − 1)² = 4 − 2√3 > 0`
    (≈ 0.5359 in lattice units — the gap that sets the glueball scale, Chapter 9 §9.2). -/
theorem massGap_QCD : 0 < (3 : ℝ) + 1 - 2 * Real.sqrt 3 := massGap_pos (by norm_num)

/-- The QCD mass gap in explicit form: `Δ(3) = (√3 − 1)²`. -/
theorem massGap_QCD_eq : (3 : ℝ) + 1 - 2 * Real.sqrt 3 = (Real.sqrt 3 - 1) ^ 2 :=
  massGap_eq (by norm_num)

/-- The weak (`q = 5`) and gravity (`q = 7`) condensate gaps are positive too —
    the increasing-`q` gaps of Chapter 9 §9.3.7 (gravity most deeply condensed). -/
theorem massGap_weak : 0 < (5 : ℝ) + 1 - 2 * Real.sqrt 5 := massGap_pos (by norm_num)

theorem massGap_gravity : 0 < (7 : ℝ) + 1 - 2 * Real.sqrt 7 := massGap_pos (by norm_num)

end Framework.YangMills
