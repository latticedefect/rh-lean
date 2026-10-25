import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Tactic.LinearCombination

/-!
# `WedgeIdentity` — the golden wedge algebra (Tom's Lemma 3.2)

Formalizes the exact algebraic identities behind `proof.md`'s "THE TETRAHEDRAL GAP IS
1/(6φ⁴) EXACTLY — Tom's Lemma 3.2 lands on the spine" (2026-07-02): the cosine deficit
between the golden closure (`cos 72° = 1/(2φ)`, five tetrahedra closing around an edge at
dihedral `2π/5`) and the actual tetrahedral dihedral (`cos θ = 1/3 = 1/n_c`) is EXACT:

> "Five tetrahedra close around an edge iff the dihedral were 2π/5, and cos 72° = 1/(2φ) —
> golden closure; the actual tetrahedron has cos θ = 1/3 = 1/n_c — rational. The cosine
> deficit is EXACT: **1/3 − 1/(2φ) = (7 − 3√5)/12 = 1/(6φ⁴) = (7 − φ⁴)/6** (φ⁴ = (7+3√5)/2;
> (7+3√5)(7−3√5) = 4). So the tetrahedral gap (January §3.5, ≈7.356°) is the ANGULAR AVATAR
> of 1/φ⁴ over Z_B = 6, and φ⁴ + 1/φ⁴ = L₄ = 7 = b: one integer — the frustration — in its
> angle form... The obstruction is a UNIT: √5 − 2 = 1/φ³, Norm = 1 — no integer rescaling
> closes it; pentagon ≠ hexagon at every scale." (`proof.md`, "THE TETRAHEDRAL GAP IS
> 1/(6φ⁴) EXACTLY", 2026-07-02)

This file proves, over `ℝ`, using Mathlib's `Real.goldenRatio` (`φ := (1+√5)/2`, from
`Mathlib.NumberTheory.Real.GoldenRatio`):

* `phi_pow4_add_inv_pow4` — the Lucas number `L₄ = 7`: `φ⁴ + φ⁻¹⁴ = 7`.
* `wedge_identity` — the tetrahedral-gap identity itself: `1/3 − 1/(2φ) = 1/(6φ⁴)`.
* `unit_obstruction` — `√5` sits a unit shift from an integer: `(√5 − 2)(√5 + 2) = 1`.
* `sqrt5_sub_two_eq_inv_phi_cubed` — the unit named: `√5 − 2 = 1/φ³` (the norm-1
  obstruction quoted above).

All four are elementary consequences of the minimal polynomial `φ² = φ + 1`
(`Real.goldenRatio_sq`) together with `φ + ψ = 1`, `φ − ψ = √5`
(`Real.goldenRatio_add_goldenConj`, `Real.goldenRatio_sub_goldenConj`), closed by
`linear_combination` against that one quadratic relation — no numerical approximation,
no decimal truncation, no `nlinarith` search.

## Contents

* `hφ3`, `hφ4` — `φ³ = 2φ + 1`, `φ⁴ = 3φ + 2` (reduction of powers of `φ` modulo the
  minimal polynomial `φ² − φ − 1 = 0`, each a one-line `linear_combination` against
  `Real.goldenRatio_sq`).
* `hφinv` — `φ⁻¹ = φ − 1` (Mathlib's `Real.inv_goldenRatio : φ⁻¹ = −ψ` composed with
  `Real.goldenRatio_add_goldenConj : φ + ψ = 1`).
* `hsqrt5_eq` — `√5 = 2φ − 1`, recovered purely from Mathlib's additive/subtractive
  golden-conjugate identities, with no unfolding of the `(1+√5)/2` abbreviation.
* `hphi3_eq_sqrt5_add_two` — `φ³ = √5 + 2`, the bridge identity used by `(c)`.
* `phi_pow4_add_inv_pow4`, `wedge_identity`, `unit_obstruction`,
  `sqrt5_sub_two_eq_inv_phi_cubed` — the four target identities (a)/(b)/(c).

## Source pointers

- `Mathlib.NumberTheory.Real.GoldenRatio` — `Real.goldenRatio`, `Real.goldenRatio_sq`,
  `Real.goldenRatio_pos`, `Real.goldenRatio_ne_zero`, `Real.inv_goldenRatio`,
  `Real.goldenRatio_add_goldenConj`, `Real.goldenRatio_sub_goldenConj`.
- `Mathlib.Analysis.Real.Sqrt` — `Real.sq_sqrt`.
- `../../proof.md`, "THE TETRAHEDRAL GAP IS 1/(6φ⁴) EXACTLY" (2026-07-02) — the informal
  statement formalized here.
-/

namespace ClassicalRH.Confluence.WedgeIdentity

/-- Local notation for `Real.goldenRatio`, matching the informal `φ` of `proof.md`. This
file does not open Mathlib's `scoped[goldenRatio]` notation, to keep the namespace
resolution unambiguous; the notation is purely local display sugar for
`Real.goldenRatio`. -/
local notation "φ" => Real.goldenRatio

/-! ## Power reduction mod the minimal polynomial `φ² = φ + 1` -/

/-- `φ³ = 2φ + 1`. -/
theorem hφ3 : φ ^ 3 = 2 * φ + 1 := by
  linear_combination (φ + 1) * Real.goldenRatio_sq

/-- `φ⁴ = 3φ + 2`. -/
theorem hφ4 : φ ^ 4 = 3 * φ + 2 := by
  linear_combination (φ ^ 2 + φ + 2) * Real.goldenRatio_sq

/-- `φ⁻¹ = φ − 1` (the golden ratio's reciprocal, as a polynomial in `φ` itself: Mathlib's
`Real.inv_goldenRatio : φ⁻¹ = −ψ` composed with `φ + ψ = 1`). -/
theorem hφinv : φ⁻¹ = φ - 1 := by
  rw [Real.inv_goldenRatio]
  linarith [Real.goldenRatio_add_goldenConj]

/-- `√5 = 2φ − 1`, recovered from Mathlib's additive/subtractive golden-conjugate
identities without unfolding the `(1+√5)/2` abbreviation. -/
theorem hsqrt5_eq : Real.sqrt 5 = 2 * φ - 1 := by
  linarith [Real.goldenRatio_add_goldenConj, Real.goldenRatio_sub_goldenConj]

/-- `φ³ = √5 + 2` — the bridge identity linking the power reduction to `√5` directly,
used by `sqrt5_sub_two_eq_inv_phi_cubed`. -/
theorem hphi3_eq_sqrt5_add_two : φ ^ 3 = Real.sqrt 5 + 2 := by
  rw [hsqrt5_eq, hφ3]; ring

/-! ## (a) The Lucas numbers `L₂ = 3`, `L₄ = 7`, `L₈ = 47` -/

/-- **`φ² + φ⁻² = 3`** (Lucas `L₂ = 3`): the same even-power pattern as
`phi_pow4_add_inv_pow4`, one step earlier — `3` is the Eisenstein/photon eigenvalue
`q + 1` at `q = 2` (`CascadeHecke.eisensteinEigenvalue`, `ward_row_sums`) appearing here
in its golden-angle form. -/
theorem phi_sq_add_inv_sq : φ ^ 2 + φ⁻¹ ^ 2 = 3 := by
  rw [hφinv]
  linear_combination (2 : ℝ) * Real.goldenRatio_sq

/-- **`φ⁴ + φ⁻¹⁴ = 7`** (Lucas `L₄ = 7`, from `φ² = φ + 1`): `proof.md`'s
`φ⁴ + 1/φ⁴ = L₄ = 7 = b`, "one integer — the frustration — in its angle form." -/
theorem phi_pow4_add_inv_pow4 : φ ^ 4 + φ⁻¹ ^ 4 = 7 := by
  rw [hφinv, hφ4]
  linear_combination (φ ^ 2 - 3 * φ + 4) * Real.goldenRatio_sq

/-- **`φ⁸ + φ⁻⁸ = 47`** (Lucas `L₈ = 47`): squaring `phi_pow4_add_inv_pow4` —
`(φ⁴+φ⁻⁴)² = φ⁸ + 2 + φ⁻⁸ = 49`, since `φ⁴·φ⁻⁴ = 1` — so `φ⁸+φ⁻⁸ = 47`. `47` is the
Weyl-Ricci extension prime named elsewhere in the framework ("Weyl-Ricci extended to
q=47"); this identity is the first direct algebraic link between that prime and the
golden power tower, found by checking the Lucas-number pattern numerically before
formalizing (`L₂,L₄,L₆,L₈,… = 3,7,18,47,…`). -/
theorem phi_pow8_add_inv_pow8 : φ ^ 8 + φ⁻¹ ^ 8 = 47 := by
  have hne : (φ : ℝ) ≠ 0 := Real.goldenRatio_ne_zero
  have hsq : (φ ^ 4 + φ⁻¹ ^ 4) ^ 2 = φ ^ 8 + 2 + φ⁻¹ ^ 8 := by
    have hinv4 : φ ^ 4 * φ⁻¹ ^ 4 = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hne, one_pow]
    ring_nf
    linear_combination (2 : ℝ) * hinv4
  rw [phi_pow4_add_inv_pow4] at hsq
  linarith [hsq]

/-! ## (b) The tetrahedral-gap identity -/

/-- **The tetrahedral gap is exactly `1/(6φ⁴)`**: `proof.md`'s central identity,
`1/3 − 1/(2φ) = 1/(6φ⁴)` — the deficit between the actual tetrahedral dihedral cosine
`1/3 = 1/n_c` and the golden-closure cosine `1/(2φ) = cos 72°`. -/
theorem wedge_identity : 1 / 3 - 1 / (2 * φ) = 1 / (6 * φ ^ 4) := by
  rw [hφ4]
  have hφ0 : φ ≠ 0 := Real.goldenRatio_ne_zero
  field_simp
  linear_combination 18 * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)

/-! ## (c) The unit obstruction -/

/-- **`√5` obstructs by a unit**: `(√5 − 2)(√5 + 2) = 1` — the norm of the "unit shift"
`√5 − 2` is exactly `1`, so no integer rescaling can close the pentagon/hexagon gap. -/
theorem unit_obstruction : (Real.sqrt 5 - 2) * (Real.sqrt 5 + 2) = 1 := by
  linear_combination Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)

/-- **The unit, named**: `√5 − 2 = 1/φ³` — `proof.md`: "the obstruction is a UNIT:
√5 − 2 = 1/φ³, Norm = 1." Proved by identifying `φ³ = √5 + 2`
(`hphi3_eq_sqrt5_add_two`) and clearing the denominator against `unit_obstruction`. -/
theorem sqrt5_sub_two_eq_inv_phi_cubed : Real.sqrt 5 - 2 = 1 / φ ^ 3 := by
  rw [hphi3_eq_sqrt5_add_two,
    eq_div_iff (by positivity : (Real.sqrt 5 + 2 : ℝ) ≠ 0)]
  exact unit_obstruction

end ClassicalRH.Confluence.WedgeIdentity
