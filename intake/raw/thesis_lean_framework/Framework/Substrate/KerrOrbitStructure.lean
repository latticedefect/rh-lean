import Framework.Bedrock.Constants
import LeanSage

/-!
# `KerrOrbitStructure` — BPT orbit radii, periods, and the 15-constituent primon

## The claim

A single **extremal** Kerr geometry (`a = M`) has, by the Bardeen–Press–Teukolsky
1972 analysis, exactly four distinct circular-orbit radii

  `r/M ∈ {1, 2, 4, 9} = {1, σ₁⁽ᵇ⁾, σ₁, n_c²}`

(horizon, ergosphere, retrograde photon sphere, retrograde ISCO). The framework
reads these four radii — and the orbital *periods* at them — as the first
appearance of its integer scaffold, *before any lattice or Brandt matrix exists*.
This is the local "Scale 1" content of source §1.0 / §1.1.

This file certifies the integer arithmetic that makes the orbit structure land on
framework constants. The radii themselves are general relativity (BPT 1972); the
identifications below are exact `Nat` facts.

## Why this matters for the framework

The cell of Chapter 4 is an extremal 8D Myers–Perry Kerr black hole. Its orbital
structure (this file) is where `{n_c, σ₁, S}` first appear — as the geometry of one
primon in isolation, not yet as walk counts on `B₂(167)`. Two arithmetic facts are
the load-bearing bridges from the radii to the rest of the framework:

  - `4^(3/2) = 8 = rank(E₈)`  (the retrograde-photon-sphere radius, raised to the
    Kepler 3/2 power, is the E₈ rank), certified here as `8² = 4³`;
  - `9^(3/2) = 27 = n_c³ = |det B₂(167)|`  (the retrograde-ISCO radius to the 3/2
    power is the color cube, which is also the absolute determinant of the level-167
    Brandt matrix), certified here as `27² = 9³` and `27 = 3³`.

Because `r^(3/2)` preserves the framework-integer character of the BPT radii, the
orbital **period** `T̂(x) = x^(3/2) + 1` (Bardeen 1970, dimensionless) evaluated at
the four radii gives `{2, 2√2+1, 9, 28}`:

  - `T̂(1) = 2 = σ₁⁽ᵇ⁾`  (orbit-b Frobenius trace),
  - `T̂(4) = 8 + 1 = 9 = n_c² = h(F₄)∨`  (color squared = dual Coxeter of F₄),
  - `T̂(9) = 27 + 1 = 28 = σ₁ · b = σ₁⁽ᵇ⁾ · dim(G₂) = dim SO(8)`.

The `x = 2` (ergosphere) period `2√2 + 1` is irrational — it carries the
Deligne–Ramanujan `2√2` bound, and is the one non-integer of the four, so it is
recorded in the prose only, not here.

The **geometric mean** of the horizon (`r = 1`) and ergosphere (`r = 2`) radii is
`√(1·2) = √2 = √q` at the isogeny prime `q = 2` — the Ramanujan–Ihara critical
circle radius on which all 14 cuspidal eigenvalues of `B₂(167)` sit. Certified here
as the squared geometric mean `1 · 2 = 2 = q`.

## The 15-constituent primon

The framework reads a single primon as a bound state of `H(167) = 15` intra-primon
Kerr-like constituents, one per supersingular `j`-invariant at level 167 (the
architectural reading of source §1.1). Two integer facts anchor this:

  - **The trace from three self-loops.** `σ₁ = Tr(B₂(167)) = 4` is *not* four
    vertices with one self-loop each; it is **three** vertices carrying self-loops
    `(1, 2, 1)` (the Pascal row at depth 2), sitting at the `j = 0`, `j = 1728`
    enhanced-automorphism CM points reduced mod 167. Certified here as
    `1 + 2 + 1 = 4 = σ₁`.

  - **The class-number tower.** The Eichler class-number formula
    `H(p) = ⌊p/12⌋ + ε(p)` gives the intra-primon constituent count at each framework
    level: `15` at the vacuum (167), `17` at the electron (197), `23` at the muon
    (263), `29` at the tau (349). The three lepton counts `{17, 23, 29}` are exactly
    the E₈ Coxeter exponents `m₅, m₇, m₈` (see `E8CoxeterExponents.lean`). Certified
    here via the floor arithmetic at each level.

## Tier discipline

- The radii `{1,2,4,9}` and the period formula `T̂(x) = x^(3/2)+1`: **theorem-grade**
  (general relativity, BPT 1972 / Bardeen 1970).
- The integer identities below (`8²=4³`, `27²=9³`, `27=3³`, `28=4·7`, the class-number
  floors): **theorem-grade** (decidable `Nat` arithmetic; this file's `by sage`).
- "These radii/periods ARE the framework's integer scaffold appearing at the
  single-primon level": **identification-grade** (the structural reading).
- "The primon IS a 15-constituent bound state": **identification-grade**.

## Source pointers

- `thesis/chapters/ch1_vacuum_part1.md` §1.0 (Scale 1, BPT radii + periods table,
  lines 17–36) and §1.1 (the Pixel; 15-constituent primon, lines 76–107).
- `fresh_derivation/610_time_crystal_connections/06_bpt_orbit_periods.sage`
  (200-bit, 6/6 PASS) — the orbital-period landing on framework integers.
- `paper_gold/verification/59_kerr_as_particles.sage` — radii + frequencies.
- Bardeen, Press, Teukolsky 1972 (ApJ 178:347); Bardeen 1970 (Nature 226:64).

## Cross-references

- `Framework/Cascade/DimensionalTower.lean` — `rank E₈ = 8`, `n_c = 3`, the
  `{3,7,11}/{4,8,12}` spin/vertex tower this orbit structure feeds.
- `Framework/Substrate/E8CoxeterExponents.lean` — `{17,23,29} = m₅,m₇,m₈`, the
  lepton class numbers as E₈ exponents.
- `Framework/Brandt/SupersingularCurveCount.lean` — `H(167) = 15`.
- `Framework/Brandt/QubitFromIsogeny.lean` — `q = 2`, the isogeny prime and the
  Ramanujan circle radius `1/√q`.
-/

namespace Framework.Substrate

/-- The isogeny prime `q = 2`. Horizon·ergosphere geometric mean is `√q`. -/
abbrev kerr_q : Nat := 2

/-- **`4^(3/2) = 8 = rank(E₈)`**, certified as `8² = 4³` (= 64). The retrograde
    photon sphere radius `r = 4M`, raised to the Kepler 3/2 power, is the E₈ rank. -/
theorem photon_sphere_radius_to_three_halves : (8 : Nat) ^ 2 = 4 ^ 3 := by sage

/-- **`9^(3/2) = 27 = n_c³`**, certified as `27² = 9³` (= 729). The retrograde ISCO
    radius `r = 9M`, raised to the Kepler 3/2 power, is the color cube. -/
theorem isco_radius_to_three_halves : (27 : Nat) ^ 2 = 9 ^ 3 := by sage

/-- **`27 = n_c³ = |det B₂(167)|`** — the ISCO-derived 27 is also the absolute
    determinant of the level-167 Brandt matrix (`det B₂(167) = -27`). -/
theorem det_brandt_abs_is_color_cubed : (27 : Nat) = 3 ^ 3 := by sage

/-- **`T̂(4) = 4^(3/2) + 1 = 8 + 1 = 9 = n_c²`** — the period at the retrograde
    photon sphere is the color squared (= dual Coxeter number of F₄). -/
theorem period_at_photon_sphere : (8 : Nat) + 1 = 3 ^ 2 := by sage

/-- **`T̂(9) = 9^(3/2) + 1 = 27 + 1 = 28`** — the period at the retrograde ISCO. -/
theorem period_at_isco : (27 : Nat) + 1 = 28 := by sage

/-- **`28 = σ₁ · b = 4 · 7 = dim SO(8)`** — the ISCO period as Brandt trace times
    Fano frustration. -/
theorem isco_period_as_sigma1_b : (28 : Nat) = 4 * 7 := by sage

/-- **`28 = σ₁⁽ᵇ⁾ · dim(G₂) = 2 · 14`** — the same ISCO period as orbit-b trace
    times the dimension of `G₂` (= genus of `X₀(167)`). -/
theorem isco_period_as_orbitb_g2 : (28 : Nat) = 2 * 14 := by sage

/-- **The geometric mean of horizon and ergosphere is `√q`.** Squared: the
    product of the horizon radius `1` and ergosphere radius `2` is `q = 2`, so the
    geometric-mean radius is `√2 = √q` — the Ramanujan–Ihara critical circle. -/
theorem horizon_ergosphere_geom_mean_sq : (1 : Nat) * 2 = kerr_q := by sage

/-- **The σ₁ = 4 trace from three `(1,2,1)` self-loops.** The Brandt trace is not
    four single self-loops but three self-looped vertices carrying `1, 2, 1`
    (the Pascal depth-2 row) at the enhanced-automorphism CM points. -/
theorem self_loop_trace_is_sigma1 : (1 : Nat) + 2 + 1 = 4 := by sage

/-- **`H(167) = ⌊167/12⌋ + 2 = 13 + 2 = 15`** — the vacuum-level constituent count
    via the Eichler class-number formula. -/
theorem class_number_167 : 167 / 12 + 2 = 15 := by sage

/-- **`H(197) = ⌊197/12⌋ + 1 = 16 + 1 = 17 = m₅`** — the electron-level count, an
    E₈ Coxeter exponent. -/
theorem class_number_197 : 197 / 12 + 1 = 17 := by sage

/-- **`H(263) = ⌊263/12⌋ + 2 = 21 + 2 = 23 = m₇`** — the muon-level count, an E₈
    Coxeter exponent. -/
theorem class_number_263 : 263 / 12 + 2 = 23 := by sage

/-- **`H(349) = ⌊349/12⌋ + 0 = 29 = m₈`** — the tau-level count, an E₈ Coxeter
    exponent (no `ε` correction since `349 ≡ 1 mod 12`). -/
theorem class_number_349 : 349 / 12 + 0 = 29 := by sage

/-- The four-level constituent tower `{15, 17, 23, 29}` is strictly increasing:
    each heavier lepton level carries more intra-primon constituents. -/
theorem constituent_tower_increasing :
    15 < 17 ∧ 17 < 23 ∧ 23 < 29 := by sage

/-- **The prograde/retrograde ISCO gap is `rank(E₈) = 8`.** For an extremal Kerr
    geometry the prograde innermost stable circular orbit sits at `r = M` (touching
    the horizon) and the retrograde ISCO at `r = 9M = n_c²·M`; the gap `9 − 1 = 8` is
    the E₈ rank. This is the orbital asymmetry underlying the Fano-shadow reading
    (file 56 §20.6): the cell's two orbital half-ellipsoids (prograde, hugging the
    horizon; retrograde, reaching `9M`) share the horizon equator (the inscribed Fano
    circle) and the supersingular curves are the cell's 15 stable orbital topologies
    inside the ergosphere — `15 = 1 + 2 + 12` = photon orbit + golden chirality pair
    + 12 trapped matter orbits (see `SupersingularCurveCount.lean`). Identification-
    grade reading; this integer gap is the theorem-grade anchor. -/
theorem prograde_retrograde_isco_gap : (9 : Nat) - 1 = 8 := by sage

/-- The retrograde-ISCO inclination profile `R₋(θ) = M(1 + 8 sin²θ)` runs from the
    horizon `M` at the pole (`θ=0`) to `9M` at the equator (`θ=π/2`); the coefficient
    `8 = rank(E₈) = 9 − 1` is the same orbital gap. Certified as `1 + 8 = 9 = n_c²`. -/
theorem retrograde_isco_profile_coefficient : (1 : Nat) + 8 = 3 ^ 2 := by sage

end Framework.Substrate
